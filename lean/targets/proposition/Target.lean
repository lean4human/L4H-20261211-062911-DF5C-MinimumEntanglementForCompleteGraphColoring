import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (p : ℝ),
    2 ≤ m → m < n → 0 < p → p < 1 →
    (2 * (n : ℝ) - (m : ℝ)) / (((m : ℝ) + 2) * (n : ℝ) - 2 * (m : ℝ)) ≤ p →
    let isMeasurement := fun (d : ℕ) (measurement : Fin m → Matrix (Fin d) (Fin d) ℂ) =>
      (Finset.univ.sum measurement = (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
      (∀ a : Fin m,
        Matrix.conjTranspose (measurement a) = measurement a ∧
        measurement a * measurement a = measurement a) ∧
      (∀ a b : Fin m, a ≠ b → measurement a * measurement b = 0)
    let admissible := fun (d : ℕ) (weights : Fin d → ℝ)
        (alice bob : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ) =>
      0 < d ∧
      (∀ i : Fin d, 0 ≤ weights i) ∧ Finset.univ.sum weights = 1 ∧
      (∀ x : Fin n, isMeasurement d (alice x)) ∧
      (∀ y : Fin n, isMeasurement d (bob y))
    let agreement := fun (d : ℕ) (weights : Fin d → ℝ)
        (alice bob : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ) (x y : Fin n) =>
      Finset.univ.sum fun a : Fin m =>
        Finset.univ.sum fun i : Fin d =>
          Finset.univ.sum fun j : Fin d =>
            Real.sqrt (weights i) * Real.sqrt (weights j) *
              ((alice x a i j) * (bob y a i j)).re
    let winningProbability := fun (d : ℕ) (weights : Fin d → ℝ)
        (alice bob : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ) =>
      Finset.univ.sum fun x : Fin n =>
        Finset.univ.sum fun y : Fin n =>
          let equalOutput := agreement d weights alice bob x y
          if x = y then
            p / (n : ℝ) * equalOutput
          else
            (1 - p) / ((n : ℝ) * ((n : ℝ) - 1)) * (1 - equalOutput)
    let entropy := fun (d : ℕ) (weights : Fin d → ℝ) =>
      -(Finset.univ.sum fun i : Fin d => weights i * Real.log (weights i)) / Real.log 2
    let attainableValues : Set ℝ :=
      { value | ∃ (d : ℕ) (weights : Fin d → ℝ)
          (alice bob : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ),
        admissible d weights alice bob ∧ winningProbability d weights alice bob = value }
    let optimalEntanglements : Set ℝ :=
      { amount | ∃ (d : ℕ) (weights : Fin d → ℝ)
          (alice bob : Fin n → Fin m → Matrix (Fin d) (Fin d) ℂ),
        admissible d weights alice bob ∧
        winningProbability d weights alice bob = sSup attainableValues ∧
        entropy d weights = amount }
    IsLeast optimalEntanglements (Real.log ((m / Nat.gcd n m : ℕ) : ℝ) / Real.log 2)
