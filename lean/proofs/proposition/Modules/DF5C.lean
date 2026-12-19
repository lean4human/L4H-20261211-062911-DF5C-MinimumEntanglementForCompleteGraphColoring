import Mathlib

noncomputable section
namespace DF
open Matrix
variable {n m d : ℕ}

/- The real Hilbert-Schmidt pairing on Schmidt-coordinate matrices. -/
abbrev M (k : ℕ) := Matrix (Fin k) (Fin k) ℂ
def Proj (A : M d) := Aᴴ = A ∧ A * A = A
def ip (X Y : M d) : ℝ := (Xᴴ * Y).trace.re
def sqn (X : M d) : ℝ := ip X X

lemma flip (X Y : M d) : ip X Y = ip Y X := by
  unfold ip
  have e := trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at e
  rw [e]
  simp

lemma plus (X Y Z : M d) : ip X (Y + Z) = ip X Y + ip X Z := by
  simp [ip, mul_add]
lemma minus (X Y Z : M d) : ip X (Y - Z) = ip X Y - ip X Z := by
  simp [ip, mul_sub]
lemma sc (X Y : M d) (t : ℝ) : ip X (t • Y) = t * ip X Y := by
  rw [ip, ip, Matrix.mul_smul, trace_smul, Complex.real_smul]
  simp
lemma plusL (X Y Z : M d) : ip (X + Y) Z = ip X Z + ip Y Z := by
  rw [flip, plus, flip Z X, flip Z Y]
lemma minusL (X Y Z : M d) : ip (X - Y) Z = ip X Z - ip Y Z := by
  rw [flip, minus, flip Z X, flip Z Y]
lemma scL (X Y : M d) (t : ℝ) : ip (t • X) Y = t * ip X Y := by
  rw [flip, sc, flip]
lemma ip_sum {ι : Type} [Fintype ι] (X : M d) (Y : ι → M d) :
    ip X (∑ i, Y i) = ∑ i, ip X (Y i) := by
  simp only [ip, Matrix.mul_sum, trace_sum, Complex.re_sum]
lemma ip_zero (X : M d) : ip X 0 = 0 := by simp [ip]

lemma formula (X : M d) : sqn X = ∑ i, ∑ j, Complex.normSq (X j i) := by
  simp [sqn, ip, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.normSq_apply]

lemma nn (X : M d) : 0 ≤ sqn X := by
  rw [formula]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma vanish {X : M d} (h : sqn X ≤ 0) : X = 0 := by
  have e := le_antisymm h (nn X)
  rw [formula, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)] at e
  ext i j
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp (e j (Finset.mem_univ _)) i (Finset.mem_univ _))

lemma left {A : M d} (h : Aᴴ = A) (X Y : M d) : ip (A * X) Y = ip X (A * Y) := by
  simp only [ip, conjTranspose_mul, h, mul_assoc]

lemma right {B : M d} (h : Bᴴ = B) (X Y : M d) : ip (X * B) Y = ip X (Y * B) := by
  unfold ip
  rw [conjTranspose_mul, h, mul_assoc, trace_mul_comm B, mul_assoc]

lemma normL {A : M d} (h : Proj A) (X : M d) : sqn (A * X) = ip X (A * X) := by
  rw [sqn, left h.1, ← mul_assoc, h.2]

lemma normR {B : M d} (h : Proj B) (X : M d) : sqn (X * B) = ip X (X * B) := by
  rw [sqn, right h.1, mul_assoc, h.2]

lemma normLR {A B : M d} (ha : Proj A) (hb : Proj B) (X : M d) :
    sqn (A * X * B) = ip X (A * X * B) := by
  rw [normR hb, left ha.1, ← mul_assoc A, ← mul_assoc A, ha.2]

lemma sumR (B : Fin n → M d) (hb : ∀ i, Proj (B i)) (X : M d) :
    ip X (X * ∑ i, B i) = ∑ i, sqn (X * B i) := by
  rw [Matrix.mul_sum, ip_sum]
  exact Finset.sum_congr rfl fun i _ => (normR (hb i) X).symm

lemma solve (B : Fin n → M d) (hb : ∀ i, Proj (B i)) (t : ℝ) (ht : 0 < t) (D : M d) :
    ∃ Z : M d, D = Z * (∑ i, B i) + t • Z := by
  let f : M d →ₗ[ℝ] M d := LinearMap.mulRight ℝ (∑ i, B i) + t • LinearMap.id
  have h : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hx
    change X * (∑ i, B i) + t • X = 0 at hx
    have eq := congrArg (ip X) hx
    rw [plus, sumR B hb, sc, ip_zero] at eq
    apply vanish
    have hn : 0 ≤ ∑ i, sqn (X * B i) := Finset.sum_nonneg fun _ _ => nn _
    exact nonpos_of_mul_nonpos_right (show t * sqn X ≤ 0 by unfold sqn; linarith) ht
  obtain ⟨Z, hz⟩ := LinearMap.surjective_of_injective h D
  exact ⟨Z, hz.symm⟩

/- For each color write D as U + t Z with U = Z times the sum of Bob projections.
The two energies at U + t Z and U - t Z differ by explicit projection norms.
The resulting gap controls both imbalance and disagreement even at the threshold. -/
def same (A B : Fin n → M d) (D : M d) := ∑ x, ip D (A x * D * B x)
def total (A B : Fin n → M d) (D : M d) := ∑ x, ip (A x * D) (A x * D * ∑ y, B y)

lemma total_nn (A B : Fin n → M d) (hb : ∀ i, Proj (B i)) (D : M d) :
    0 ≤ total A B D := by
  exact Finset.sum_nonneg fun i _ => by
    rw [sumR B hb]
    exact Finset.sum_nonneg fun _ _ => nn _

lemma sqminus (X Y : M d) : sqn (X-Y) = sqn X + sqn Y - 2 * ip X Y := by
  rw [sqn, minusL, minus, minus, flip Y X, sqn, sqn]
  ring

lemma one_gap {A B : M d} (ha : Proj A) (hb : Proj B) (U V : M d) :
    sqn (A*U - V*B) ≤ 2 * (sqn (A*U) + sqn (V*B)) - ip (U+V) (A*(U+V)*B) := by
  let W := A*(U+V)*B
  have e : ip (A*U + V*B) W = ip (U+V) W := by
    have aw : A*W = W := by
      unfold W
      rw [← mul_assoc, ← mul_assoc, ha.2]
    have wb : W*B = W := by
      unfold W
      rw [mul_assoc, hb.2]
    rw [plusL, left ha.1, right hb.1, aw, wb, plusL]
  have hw := nn (A*U + V*B - W)
  have ew : sqn W = ip (U+V) W := normLR ha hb _
  rw [sqminus, e, ew] at hw
  have eq : sqn (A*U+V*B) = sqn (A*U)+sqn (V*B)+2*ip (A*U) (V*B) := by
    rw [sqn, plusL, plus, plus, flip (V*B) (A*U), sqn, sqn]
    ring
  rw [eq] at hw
  rw [sqminus]
  change _ ≤ _ - ip (U+V) W
  linarith

lemma energy (T U Z : M d) (hT : Tᴴ = T) (hU : Z*T = U) (t : ℝ) :
    ip (U + t • Z) ((U + t • Z)*T) =
      ip (U - t • Z) ((U - t • Z)*T) + 4*t*sqn U := by
  have he : ip Z (U*T) = ip U U := by rw [← right hT, hU]
  simp only [add_mul, sub_mul, Matrix.smul_mul, plusL, minusL, plus, minus, scL, sc,
    hU, he, sqn]
  ring

lemma energy_total (A B : Fin n → M d) (hb : ∀ i, Proj (B i))
    (U Z : M d) (hu : Z * ∑ i, B i = U) (t : ℝ) :
    total A B (U+t • Z) = total A B (U-t • Z) + 4*t*∑ i, sqn (A i * U) := by
  have ht : (∑ i, B i)ᴴ = ∑ i, B i := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hb i).1
  unfold total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, mul_sub, Matrix.mul_smul]
  exact energy _ _ _ ht (by rw [mul_assoc, hu]) t

lemma energy_norm (B : Fin n → M d) (hb : ∀ i, Proj (B i))
    (U Z : M d) (hu : Z * ∑ i, B i = U) (t : ℝ) :
    t^2 * sqn (U+t • Z) = t^2 * sqn (U-t • Z) + 4*t*∑ i, sqn ((t • Z) * B i) := by
  rw [← sumR B hb, Matrix.smul_mul, hu, scL, sc, sqminus]
  simp only [sqn, plusL, plus, sc, scL, flip U Z]
  ring

def gap (A B : Fin n → M d) (t : ℝ) (D : M d) :=
  total A B D + t^2 * sqn D - 2*t*same A B D

lemma estimate (A B : Fin n → M d) (ha : ∀ i, Proj (A i)) (hb : ∀ i, Proj (B i))
    (t : ℝ) (ht : 0 < t) (U Z : M d) (hu : Z * ∑ i, B i = U) :
    t^2 * sqn (U-t • Z) + 2*t*∑ i, sqn (A i*U - (t • Z)*B i) ≤ gap A B t (U+t • Z) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one_gap (ha i) (hb i) U (t • Z))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  unfold gap same
  rw [energy_total A B hb U Z hu t, energy_norm B hb U Z hu t]
  linarith only [mul_le_mul_of_nonneg_left h ht.le, total_nn A B hb (U-t • Z)]

lemma critical (A B : Fin n → M d) (ha : ∀ i, Proj (A i)) (hb : ∀ i, Proj (B i))
    (t : ℝ) (ht : 0 < t) (D : M d) :
    0 ≤ gap A B t D ∧ (gap A B t D = 0 →
      D * (∑ i, B i) = t • D ∧ ∀ i, A i * D = D * B i) := by
  obtain ⟨Z, hz⟩ := solve B hb t ht D
  let U := Z * ∑ i, B i
  change D = U + t • Z at hz
  rw [hz]
  have e := estimate A B ha hb t ht U Z rfl
  have f : 0 ≤ ∑ i, sqn (A i * U - (t • Z)*B i) := Finset.sum_nonneg fun _ _ => nn _
  have g := mul_nonneg (sq_nonneg t) (nn (U - t • Z))
  have k := mul_nonneg (show 0 ≤ 2*t by positivity) f
  refine ⟨le_trans (add_nonneg g k) e, fun eq => ?_⟩
  rw [eq] at e
  have u := sub_eq_zero.mp (vanish (X := U - t • Z)
    (nonpos_of_mul_nonpos_right (by linarith) (show 0 < t^2 by positivity)))
  have z : ∑ i, sqn (A i * U - (t • Z)*B i) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (show 0 < 2*t by positivity)) f
  constructor
  · have b : (t • Z) * (∑ i, B i) = t • U := by rw [Matrix.smul_mul]
    rw [u, add_mul, b, u, smul_add]
  intro i
  have r := sub_eq_zero.mp (vanish ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => nn _)).mp z i (Finset.mem_univ _)).le)
  rw [← u] at r
  rw [← u, mul_add, add_mul, r]

/- On an equal-weight block, a compressed projection has integral trace.
Summing these traces gives the arithmetic constraint on the multiplicity. -/
def state (w : Fin d → ℝ) : M d := diagonal fun i => (Real.sqrt (w i) : ℂ)
def ent (w : Fin d → ℝ) :=
  -(∑ i, w i * Real.log (w i)) / Real.log 2

lemma trace_nat (P : M d) (h : P * P = P) : ∃ k : ℕ, P.trace = k := by
  have e : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, h]
  have htr := (LinearMap.isProj_range_iff_isIdempotentElem _ |>.mpr e).trace
  rw [Matrix.trace_toLin'_eq] at htr
  exact ⟨_, htr⟩

lemma state_star (w : Fin d → ℝ) : (state w)ᴴ = state w := by
  simp [state]

lemma state_mul (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    state w * state w = diagonal (fun i => (w i : ℂ)) := by
  rw [state, diagonal_mul_diagonal]
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]

lemma comm {A B : M d} (ha : Proj A) (hb : Proj B)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : A * state w = state w * B)
    (i j : Fin d) (hne : w i ≠ w j) : B i j = 0 := by
  have h := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul, conjTranspose_mul, state_star, ha.1, hb.1] at h
  have e : B * (state w * state w) = state w * state w * B := by
    rw [← mul_assoc, ← h, mul_assoc, hs, mul_assoc]
  rw [state_mul w hw] at e
  have q := congrArg (fun X : M d => X i j) e
  rw [mul_diagonal, diagonal_mul] at q
  have v : ((w i : ℂ) - (w j : ℂ)) * B i j = 0 := by rw [sub_mul, ← q]; ring
  exact (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

lemma trace_block (B : M d) (hb : Proj B) (w : Fin d → ℝ)
    (he : ∀ i j, w i ≠ w j → B i j = 0) (r : ℝ) :
    ∃ k : ℕ, (∑ i ∈ Finset.univ.filter (fun i => w i = r), B i i) = (k : ℂ) := by
  classical
  let P : M d := diagonal fun i => if w i = r then 1 else 0
  have p : P * P = P := by
    unfold P
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have c : B * P = P * B := by
    ext i j
    rw [show P = _ from rfl, mul_diagonal, diagonal_mul]
    by_cases e : w i = w j
    · rw [e, mul_comm]
    · simp [he i j e]
  have e : (P * B) * (P * B) = P * B := by
    rw [← mul_assoc, mul_assoc P B P, c, ← mul_assoc, p, mul_assoc, hb.2]
  obtain ⟨k, hk⟩ := trace_nat _ e
  refine ⟨k, ?_⟩
  rw [← hk, Matrix.trace, Finset.sum_filter]
  simp [P, diagonal_mul, ite_mul]

lemma block_count (A B : Fin n → M d) (ha : ∀ i, Proj (A i)) (hb : ∀ i, Proj (B i))
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ x, A x * state w = state w * B x)
    (ht : state w * (∑ x, B x) = ((n : ℝ) / m) • state w)
    (hm : 0 < m) (r : ℝ) (hr : 0 < r) :
    m ∣ n * (Finset.univ.filter (fun i => w i = r)).card := by
  classical
  let F := Finset.univ.filter (fun i => w i = r)
  choose k hk using fun x => trace_block (B x) (hb x) w (comm (ha x) (hb x) w hw (hs x)) r
  have hv (i : Fin d) (hi : i ∈ F) : ∑ x, B x i i = (n : ℂ) / m := by
    have q := congrArg (fun X : M d => X i i) ht
    rw [state, diagonal_mul, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
      mul_comm ((n : ℂ) / m)] at q
    have h : 0 < w i := (Finset.mem_filter.mp hi).2.symm ▸ hr
    exact mul_left_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr h).ne') q
  have eq : ((∑ x, k x : ℕ) : ℂ) = F.card * ((n : ℂ) / m) := by
    rw [Nat.cast_sum]
    simp_rw [← hk]
    rw [Finset.sum_comm, Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← mul_div_assoc, eq_div_iff hm', mul_comm _ (n : ℂ), mul_comm _ (m : ℂ)] at eq
  exact ⟨∑ x, k x, by exact_mod_cast eq.symm⟩

/- The reduced denominator divides each positive multiplicity, bounding every weight. -/
lemma reduced (hn : 0 < n) (hm : 0 < m) :
    0 < m / Nat.gcd n m ∧ 0 < n / Nat.gcd n m ∧
    Nat.gcd n m * (m / Nat.gcd n m) = m ∧ Nat.gcd n m * (n / Nat.gcd n m) = n := by
  have a := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have b := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at a; omega),
    Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at b; omega), a, b⟩

lemma card_div {k : ℕ} (hn : 0 < n) (hm : 0 < m) (h : m ∣ n*k) : m / Nat.gcd n m ∣ k := by
  obtain ⟨_, _, a, b⟩ := reduced hn hm
  have g := Nat.gcd_pos_of_pos_left m hn
  apply (Nat.coprime_div_gcd_div_gcd g).symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left g
  rw [a, ← mul_assoc, b]
  exact h

lemma weight_bound (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ r : ℝ, 0 < r → k ∣ (Finset.univ.filter fun i => w i = r).card)
    (i : Fin d) (hi : 0 < w i) : w i ≤ (k : ℝ)⁻¹ := by
  classical
  let F := Finset.univ.filter (fun j => w j = w i)
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨i, by simp [F]⟩
  have hle : k ≤ F.card := Nat.le_of_dvd pos (h _ hi)
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (F.card : ℝ) * w i := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hi.le
    _ = ∑ j ∈ F, w j := by
      rw [Finset.sum_congr (s₂ := F) (g := fun _ => w i) rfl
        (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j, w j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun j _ _ => hw j)
    _ = 1 := hs

lemma lower_ent (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ r : ℝ, 0 < r → k ∣ (Finset.univ.filter fun i => w i = r).card) :
    Real.log k / Real.log 2 ≤ ent w := by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [← neg_le_neg_iff, neg_neg]
  calc
    _ ≤ ∑ i, w i * (-Real.log k) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hw i).eq_or_lt with hz | hp
      · simp [← hz]
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [← Real.log_inv]
      exact Real.log_le_log hp (weight_bound w hw hs hk h i hp)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

def flat (d : ℕ) (_ : Fin d) : ℝ := (d : ℝ)⁻¹
lemma flat_sum (hd : 0 < d) : ∑ i, flat d i = 1 := by
  simp [flat, hd.ne']
lemma flat_ent (hd : 0 < d) : ent (flat d) = Real.log d / Real.log 2 := by
  unfold ent
  have e : ∑ i, flat d i * Real.log (flat d i) =
      (∑ i, flat d i) * Real.log ((d : ℝ)⁻¹) := by rw [Finset.sum_mul]; rfl
  rw [e, flat_sum hd, one_mul, Real.log_inv, neg_neg]

/- The entrywise convention in the game puts the transpose on Bob's side. -/
abbrev Family (n m d : ℕ) := Fin n → Fin m → M d

def Measure (A : Fin m → M d) :=
  (∑ a, A a) = 1 ∧ (∀ a, Proj (A a)) ∧ ∀ a b, a ≠ b → A a * A b = 0

def Valid (w : Fin d → ℝ) (A B : Family n m d) :=
  0 < d ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ x, Measure (A x)) ∧ (∀ x, Measure (B x))

def matchVal (w : Fin d → ℝ) (A B : Family n m d) (x y : Fin n) :=
  ∑ a, ∑ i, ∑ j, Real.sqrt (w i) * Real.sqrt (w j) *
      ((A x a i j) * (B y a i j)).re

def score (p : ℝ) (w : Fin d → ℝ) (A B : Family n m d) :=
  ∑ x, ∑ y, if x = y then p / n * matchVal w A B x y
    else (1-p) / ((n : ℝ) * (n-1 : ℝ)) * (1-matchVal w A B x y)

def trFamily (B : Family n m d) : Family n m d := fun y b => (B y b)ᵀ

lemma trans_measure (A : Fin m → M d) (ha : Measure A) :
    Measure (fun a => (A a)ᵀ) := by
  refine ⟨?_, fun i => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · rw [← transpose_sum, ha.1, transpose_one]
  · have h := congrArg Matrix.transpose (ha.2.1 i).1
    ext j k
    exact congrArg (fun X : M d => X j k) h
  · rw [← transpose_mul, (ha.2.1 i).2]
  · rw [← transpose_mul, ha.2.2 j i (Ne.symm h), transpose_zero]

lemma norm_state (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    sqn (state w) = 1 := by
  rw [sqn, ip, state_star, state_mul w hw, trace_diagonal, Complex.re_sum]
  simpa using hs

lemma match_ip (w : Fin d → ℝ) (A B : M d) :
    ip (state w) (A * state w * Bᵀ) =
      ∑ i, ∑ j, Real.sqrt (w i) * Real.sqrt (w j) * ((A i j) * (B i j)).re := by
  rw [ip, state_star, state, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal, transpose_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

def diagSum (D : M d) (A B : Family n m d) :=
  ∑ a, same (fun x => A x a) (fun y => B y a) D
def fullSum (D : M d) (A B : Family n m d) :=
  ∑ a, total (fun x => A x a) (fun y => B y a) D

lemma diag_match (w : Fin d → ℝ) (A B : Family n m d) :
    diagSum (state w) A (trFamily B) = ∑ x, matchVal w A B x x := by
  unfold diagSum same trFamily matchVal
  rw [Finset.sum_comm]
  simp_rw [match_ip]

lemma full_match (w : Fin d → ℝ) (A B : Family n m d) (ha : ∀ x, Measure (A x)) :
    fullSum (state w) A (trFamily B) = ∑ x, ∑ y, matchVal w A B x y := by
  unfold fullSum total matchVal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm (f := fun y a => ∑ i, ∑ j, Real.sqrt (w i) * Real.sqrt (w j) *
    ((A x a i j) * (B y a i j)).re)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum, ip_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [left (ha x |>.2.1 a).1, ← mul_assoc, ← mul_assoc, (ha x |>.2.1 a).2]
  exact match_ip _ _ _

def rate (n : ℕ) (p : ℝ) := (1-p) / ((n : ℝ) * (n-1 : ℝ))
def cost (n : ℕ) (p u v : ℝ) :=
  (n : ℝ)*((n : ℝ)-1)*rate n p + (p/n + rate n p)*u - rate n p*v

lemma score_eq (p : ℝ) (w : Fin d → ℝ) (A B : Family n m d) (ha : ∀ x, Measure (A x)) :
    score p w A B = cost n p (diagSum (state w) A (trFamily B))
      (fullSum (state w) A (trFamily B)) := by
  rw [diag_match, full_match w A B ha]
  let f := matchVal w A B
  have row (x : Fin n) :
      (∑ y, if x = y then p/n*f x y else rate n p*(1-f x y)) =
        ((n : ℝ)-1)*rate n p + (p/n + rate n p)*f x x - rate n p*∑ y, f x y := by
    have e (y : Fin n) : (if x = y then p/n*f x y else rate n p*(1-f x y)) =
        rate n p - rate n p*f x y +
        if x = y then (p/n+rate n p)*f x x-rate n p else 0 := by
      by_cases he : x = y
      · subst y; simp only [ite_true]; ring
      · simp only [he, ite_false]; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring
  change (∑ x, ∑ y, if x = y then p/n*f x y else rate n p*(1-f x y)) = _
  simp_rw [row]
  unfold cost
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, f]
  ring

/- At and above the critical input probability every color gap must vanish at equality. -/
def goalVal (n m : ℕ) (p : ℝ) : ℝ := cost n p n ((n : ℝ) * (n / (m : ℝ)))

lemma diag_one (A B : Fin m → M d) (ha : Measure A) (hb : Measure B) (D : M d) :
    ∑ i, ip D (A i * D * B i) ≤ sqn D := by
  have h (i : Fin m) : ip D (A i * D * B i) ≤ ip D (A i * D) := by
    have t := nn (A i * D - A i * D * B i)
    rw [sqminus, normLR (ha.2.1 i) (hb.2.1 i), normL (ha.2.1 i), left (ha.2.1 i).1,
      ← mul_assoc, ← mul_assoc, (ha.2.1 i).2] at t
    linarith
  apply le_trans (Finset.sum_le_sum (fun i _ => h i))
  rw [← ip_sum, ← Matrix.sum_mul, ha.1, one_mul, sqn]

lemma diag_limit (A B : Family n m d) (ha : ∀ x, Measure (A x)) (hb : ∀ x, Measure (B x))
    (D : M d) (hd : sqn D = 1) : diagSum D A B ≤ n := by
  unfold diagSum same
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum (fun x _ => diag_one _ _ (ha x) (hb x) D))
  simp [hd]

lemma rates (hn : 1 < n) (hm : 0 < m) (p : ℝ) (hp : p < 1)
    (hc : (2 * (n : ℝ) - m) / (((m : ℝ) + 2) * n - 2 * m) ≤ p) :
    0 < rate n p ∧ 0 ≤ p/n + rate n p - 2*(n/(m : ℝ))*rate n p := by
  have n1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have n0 : 0 < (n : ℝ) := by linarith
  have m0 : 0 < (m : ℝ) := by positivity
  have n2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have dh : 0 < ((m : ℝ)+2)*n-2*m := by nlinarith
  have q := (div_le_iff₀ dh).mp hc
  unfold rate
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  constructor
  · exact div_pos (by linarith) (by positivity)
  · field_simp
    linarith only [q]

lemma compare_cost (hn : 1 < n) (hm : 0 < m) (p : ℝ) (hp : p < 1)
    (hc : (2 * (n : ℝ) - m) / (((m : ℝ) + 2) * n - 2 * m) ≤ p)
    (u v : ℝ) (hu : u ≤ n)
    (hv : 0 ≤ v + (m : ℝ)*(n/(m : ℝ))^2 - 2*(n/(m : ℝ))*u) :
    cost n p u v ≤ goalVal n m p ∧ (cost n p u v = goalVal n m p →
      v + (m : ℝ)*(n/(m : ℝ))^2 - 2*(n/(m : ℝ))*u = 0) := by
  obtain ⟨hr, ht⟩ := rates hn hm p hp hc
  have e : goalVal n m p - cost n p u v =
      (p/n + rate n p - 2*(n/(m : ℝ))*rate n p) * (n-u) +
      rate n p * (v + (m : ℝ)*(n/(m : ℝ))^2 - 2*(n/(m : ℝ))*u) := by
    unfold goalVal cost
    rw [show (m : ℝ)*(n/(m : ℝ))^2 = n*(n/(m : ℝ)) by field_simp]
    ring
  have z := mul_nonneg ht (sub_nonneg.mpr hu)
  constructor
  · exact sub_nonneg.mp (e.symm ▸ add_nonneg z (mul_nonneg hr.le hv))
  intro he
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [e, z, he]) hr) hv

lemma certify (hn : m < n) (hm : 2 ≤ m) (p : ℝ) (hp : p < 1)
    (hc : (2 * (n : ℝ) - m) / (((m : ℝ) + 2) * n - 2 * m) ≤ p)
    (w : Fin d → ℝ) (A B : Family n m d) (h : Valid w A B) :
    score p w A B ≤ goalVal n m p ∧ (score p w A B = goalVal n m p →
      Real.log ((m / Nat.gcd n m : ℕ) : ℝ) / Real.log 2 ≤ ent w) := by
  obtain ⟨_, hw, hs, ha, hb⟩ := h
  let D := state w
  let C := trFamily B
  let t := (n : ℝ)/m
  have hC (x : Fin n) : Measure (C x) := trans_measure _ (hb x)
  have hD : sqn D = 1 := norm_state _ hw hs
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have ht : 0 < t := by unfold t; positivity
  let f := fun a => gap (fun x => A x a) (fun x => C x a) t D
  have hcrit (a : Fin m) := critical (fun x => A x a) (fun x => C x a)
    (fun x => (ha x).2.1 a) (fun x => (hC x).2.1 a) t ht D
  have hf (a : Fin m) (_ : a ∈ Finset.univ) : 0 ≤ f a := (hcrit a).1
  have e : ∑ a, f a = fullSum D A C + m*t^2 - 2*t*diagSum D A C := by
    simp only [f, gap, fullSum, diagSum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hD, mul_one]
  have hh := Finset.sum_nonneg hf
  rw [e] at hh
  obtain ⟨h1,h2⟩ := compare_cost (by omega : 1 < n) hm0 p hp hc _ _
    (diag_limit A C ha hC D hD) hh
  rw [score_eq p w A B ha]
  refine ⟨h1, fun he => ?_⟩
  have z := (Finset.sum_eq_zero_iff_of_nonneg hf).mp (e.trans (h2 he))
  let a : Fin m := ⟨0,hm0⟩
  obtain ⟨bal, sy⟩ := (hcrit a).2 (z a (Finset.mem_univ _))
  apply lower_ent _ hw hs (reduced hn0 hm0).1
  intro r hr
  exact card_div hn0 hm0 (block_count (fun x => A x a) (fun x => C x a)
    (fun x => (ha x).2.1 a) (fun x => (hC x).2.1 a) w hw sy bal hm0 r hr)

/- Fourier phases of two orders enforce both orthogonality and balance. -/
def root (k : ℕ) := Complex.exp (2 * Real.pi * Complex.I / k)
def phase (k a i : ℕ) := root k ^ (i*a)
lemma swap_phase (k i j : ℕ) : phase k i j = phase k j i := by
  simp only [phase, Nat.mul_comm]
lemma phase_unit {k : ℕ} (hk : 0 < k) (a i : ℕ) :
    phase k a i * star (phase k a i) = 1 := by
  have h : ‖root k‖ = 1 :=
    (Complex.isPrimitiveRoot_exp k hk.ne').norm'_eq_one hk.ne'
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase, norm_pow, h]
  simp

lemma sum_phases {k : ℕ} (hk : 0 < k) (i j : ℕ) (hi : i < k) (hj : j < k) :
    (∑ a : Fin k, phase k a.val i * star (phase k a.val j)) =
      if i = j then (k : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [phase_unit hk, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [hij, ite_false]
  let r := root k
  have h : IsPrimitiveRoot r k := Complex.isPrimitiveRoot_exp k hk.ne'
  let z := r^i * star (r^j)
  have hz : z ≠ 1 := by
    intro he
    have hu : r^j * star (r^j) = 1 := by
      simpa only [phase, mul_one, r] using phase_unit hk 1 j
    have b : star (r^j) ≠ 0 := right_ne_zero_of_mul_eq_one hu
    exact hij (h.pow_inj hi hj (mul_right_cancel₀ b (he.trans hu.symm)))
  have hz' : z^k = 1 := by
    rw [show z = r^i * star (r^j) by rfl, mul_pow, ← star_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm i k, Nat.mul_comm j k, pow_mul, pow_mul, h.pow_eq_one]
    simp
  have a : ∑ l ∈ Finset.range k, z^l = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
    rw [geom_sum_mul, hz', sub_self]
  rw [← Fin.sum_univ_eq_sum_range] at a
  simpa only [phase, pow_mul, star_pow, z, r, mul_pow] using a

def amp (n d x a i : ℕ) := phase n x i * phase d a i
def kernel (n d x a : ℕ) : M d :=
  Matrix.of fun i j => amp n d x a i * star (amp n d x a j) / (d : ℂ)

lemma columns (hn : 0 < n) (hd : 0 < d) (x : ℕ) (a b : Fin d) :
    (∑ j : Fin d, star (amp n d x a j) * amp n d x b j) =
      if a = b then (d : ℂ) else 0 := by
  have e (j : Fin d) : star (amp n d x a j) * amp n d x b j =
      phase d j b * star (phase d j a) := by
    rw [amp, amp, star_mul, swap_phase d j.val b.val, swap_phase d j.val a.val]
    calc
      _ = (phase n x j * star (phase n x j)) *
        (phase d b j * star (phase d a j)) := by ring
      _ = _ := by rw [phase_unit hn, one_mul]
  simp_rw [e]
  rw [sum_phases hd _ _ b.isLt a.isLt]
  simp [Fin.val_inj, eq_comm]

lemma kernel_star (n d x a : ℕ) : (kernel n d x a)ᴴ = kernel n d x a := by
  ext i j
  simp [kernel, mul_comm]

lemma kernel_mul (hn : 0 < n) (hd : 0 < d) (x : ℕ) (a b : Fin d) :
    kernel n d x a * kernel n d x b = if a = b then kernel n d x a else 0 := by
  ext i j
  rw [mul_apply]
  have e (k : Fin d) : (kernel n d x a) i k * (kernel n d x b) k j =
      (amp n d x a i * star (amp n d x b j) / (d : ℂ)^2) *
      (star (amp n d x a k) * amp n d x b k) := by
    simp only [kernel, Matrix.of_apply]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, columns hn hd]
  by_cases h : a = b
  · subst b
    simp only [ite_true, kernel, Matrix.of_apply]
    field_simp
  · simp [h]

lemma kernel_sum (hn : 0 < n) (hd : 0 < d) (x : ℕ) :
    (∑ a : Fin d, kernel n d x a) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  have e (a : Fin d) : kernel n d x a i j =
      (phase n x i * star (phase n x j) / (d : ℂ)) * (phase d a i * star (phase d a j)) := by
    simp only [kernel, Matrix.of_apply, amp, star_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_phases hd _ _ i.isLt j.isLt]
  by_cases h : i = j
  · subst j
    simp only [ite_true, phase_unit hn]
    rw [one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
  · simp [h, Fin.val_inj]

lemma kernel_balance (hn : 0 < n) (hd : 0 < d) (hle : d ≤ n) (a : ℕ) :
    (∑ x : Fin n, kernel n d x a) = ((n : ℝ)/d) • (1 : M d) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  have e (x : Fin n) : kernel n d x a i j =
      (phase d a i * star (phase d a j) / (d : ℂ)) * (phase n x i * star (phase n x j)) := by
    simp only [kernel, Matrix.of_apply, amp, star_mul]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, sum_phases hn _ _ (lt_of_lt_of_le i.isLt hle) (lt_of_lt_of_le j.isLt hle)]
  by_cases h : i = j
  · subst j
    simp only [ite_true, phase_unit hd, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  · simp [h, Fin.val_inj]

/- Disjoint color groups allow the Schmidt dimension to be the reduced denominator. -/
variable {g k : ℕ}

def divided (X : Fin n ≃ Fin g × Fin k) (Y : Fin m ≃ Fin g × Fin d) : Family n m d :=
  fun x a => if (X x).1 = (Y a).1 then kernel k d (X x).2 (Y a).2 else 0

lemma groups_measure (X : Fin n ≃ Fin g × Fin k) (Y : Fin m ≃ Fin g × Fin d)
    (hk : 0 < k) (hd : 0 < d) (x : Fin n) : Measure (divided X Y x) := by
  refine ⟨?_, fun a => ?_, fun a b h => ?_⟩
  · let F := fun a : Fin g × Fin d =>
      if (X x).1 = a.1 then kernel k d (X x).2 a.2 else 0
    change (∑ a, F (Y a)) = _
    rw [Equiv.sum_comp Y F, Fintype.sum_prod_type]
    change (∑ i : Fin g, ∑ a : Fin d, if (X x).1 = i then kernel k d (X x).2 a else 0) = _
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact kernel_sum hk hd _
  · unfold divided
    split
    · exact ⟨kernel_star _ _ _ _, by rw [kernel_mul hk hd]; simp⟩
    · exact ⟨conjTranspose_zero, zero_mul _⟩
  · unfold divided
    split_ifs with h1 h2
    · have ne : (Y a).2 ≠ (Y b).2 :=
        fun e => h (Y.injective (Prod.ext (h1.symm.trans h2) e))
      rw [kernel_mul hk hd]
      simp [ne]
    all_goals simp

lemma groups_balance (X : Fin n ≃ Fin g × Fin k) (Y : Fin m ≃ Fin g × Fin d)
    (hk : 0 < k) (hd : 0 < d) (hle : d ≤ k) (a : Fin m) :
    ∑ x, divided X Y x a = ((k : ℝ) / d) • (1 : M d) := by
  let F := fun x : Fin g × Fin k =>
    if x.1 = (Y a).1 then kernel k d x.2 (Y a).2 else 0
  change (∑ x, F (X x)) = _
  rw [Equiv.sum_comp X F, Fintype.sum_prod_type]
  change (∑ i : Fin g, ∑ x : Fin k, if i = (Y a).1 then kernel k d x (Y a).2 else 0) = _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact kernel_balance hk hd hle _

lemma grouped (hn : m < n) (hm : 0 < m) (hg : 0 < g)
    (he : g*d = m) (hf : g*k = n) :
    ∃ A : Family n m d, (∀ x, Measure (A x)) ∧
      ∀ a, ∑ x, A x a = ((n : ℝ)/m) • (1 : M d) := by
  let X : Fin n ≃ Fin g × Fin k := Fintype.equivOfCardEq (by simp [hf])
  let Y : Fin m ≃ Fin g × Fin d := Fintype.equivOfCardEq (by simp [he])
  have hd : 0 < d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at he; omega)
  have hdk : d < k := lt_of_mul_lt_mul_left (show g*d < g*k by omega) (by omega)
  have hk : 0 < k := by omega
  refine ⟨divided X Y, groups_measure X Y hk hd, fun a => ?_⟩
  rw [groups_balance X Y hk hd hdk.le]
  have e : (n : ℝ)/m = (k : ℝ)/d := by
    rw [← he, ← hf, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [e]

/- The uniform strategy attains the upper bound, so its score is the actual supremum. -/
lemma flat_comm (A : M d) : A * state (flat d) = state (flat d) * A := by
  ext i j
  rw [state, diagonal_mul, mul_diagonal, flat, flat, mul_comm]

lemma synced (A : Family n m d) (ha : ∀ x, Measure (A x)) (D : M d)
    (hd : sqn D = 1) (hc : ∀ X : M d, X * D = D * X) :
    diagSum D A A = n := by
  have e (x : Fin n) (a : Fin m) : A x a * D * A x a = A x a * D := by
    rw [hc, mul_assoc, (ha x |>.2.1 a).2]
  unfold diagSum same
  rw [Finset.sum_comm]
  simp_rw [e]
  have one (x : Fin n) : ∑ a, ip D (A x a * D) = 1 := by
    rw [← ip_sum, ← Matrix.sum_mul, (ha x).1, one_mul]
    exact hd
  simp [one]

lemma balanced (A : Family n m d) (ha : ∀ x, Measure (A x)) (D : M d)
    (hd : sqn D = 1) (t : ℝ) (ht : ∀ a, ∑ x, A x a = t • (1 : M d)) :
    fullSum D A A = n*t := by
  have e (x : Fin n) (a : Fin m) :
      ip (A x a*D) (A x a*D * ∑ y, A y a) = t * ip D (A x a*D) := by
    rw [ht, Matrix.mul_smul, mul_one, sc, ← normL (ha x |>.2.1 a)]
    rfl
  unfold fullSum total
  rw [Finset.sum_comm]
  have one (x : Fin n) : ∑ a, t*ip D (A x a * D) = t := by
    rw [← Finset.mul_sum, ← ip_sum, ← Matrix.sum_mul, (ha x).1, one_mul,
      show ip D D = 1 from hd, mul_one]
  simp_rw [e, one]
  simp

lemma achieve (hn : m < n) (hm : 0 < m) (p : ℝ) :
    ∃ (d : ℕ) (w : Fin d → ℝ) (A B : Family n m d),
      Valid w A B ∧ score p w A B = goalVal n m p ∧
      ent w = Real.log ((m / Nat.gcd n m : ℕ) : ℝ) / Real.log 2 := by
  have hn0 := lt_trans hm hn
  obtain ⟨hd, _, he, hf⟩ := reduced hn0 hm
  obtain ⟨A, ha, ht⟩ := grouped hn hm (Nat.gcd_pos_of_pos_left m hn0) he hf
  let d := m / Nat.gcd n m
  have hw (i : Fin d) : 0 ≤ flat d i := by unfold flat; positivity
  have hD := norm_state _ hw (flat_sum hd)
  have hA : trFamily (trFamily A) = A := by funext x a; exact transpose_transpose _
  refine ⟨d, flat d, A, trFamily A, ⟨hd, hw, flat_sum hd, ha, fun x => trans_measure _ (ha x)⟩,
    ?_, flat_ent hd⟩
  rw [score_eq _ _ _ _ ha, hA, synced A ha _ hD flat_comm, balanced A ha _ hD _ ht]
  rfl

def vals (n m : ℕ) (p : ℝ) : Set ℝ :=
  {v | ∃ (d : ℕ) (w : Fin d → ℝ) (A B : Family n m d), Valid w A B ∧ score p w A B = v}

lemma least (n m : ℕ) (p : ℝ) (hm : 2 ≤ m) (hn : m < n) (hp : p < 1)
    (hc : (2 * (n : ℝ) - m) / (((m : ℝ) + 2) * n - 2 * m) ≤ p) :
    IsLeast {e : ℝ | ∃ (d : ℕ) (w : Fin d → ℝ) (A B : Family n m d),
      Valid w A B ∧ score p w A B = sSup (vals n m p) ∧ ent w = e}
      (Real.log ((m / Nat.gcd n m : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨d,w,A,B,h,hwin,hent⟩ := achieve hn (by omega) p
  have hg : IsGreatest (vals n m p) (goalVal n m p) := by
    refine ⟨⟨d,w,A,B,h,hwin⟩, ?_⟩
    rintro _ ⟨d',w',A',B',h',rfl⟩
    exact (certify hn hm p hp hc w' A' B' h').1
  rw [hg.csSup_eq]
  refine ⟨⟨d,w,A,B,h,hwin,hent⟩, ?_⟩
  rintro _ ⟨d',w',A',B',h',eq,rfl⟩
  exact (certify hn hm p hp hc w' A' B' h').2 eq

end DF
