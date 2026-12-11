# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum entanglement for optimal quantum play in complete-graph coloring

## Original statement

    For the complete-graph coloring game described below, determine the least entanglement needed to attain its quantum value for every choice of parameters in the stated range. Write $\omega_q(n,m,p)=\sup_S W_p(S)$, where $W_p(S)$ is the winning probability of a finite-dimensional pure quantum strategy $S$. For a normalized pure state with squared Schmidt coefficients $(q_i)_i$, measure entanglement in ebits by $E(S)=-\sum_i q_i\log_2 q_i$, with $0\log_2 0=0$.
    
    Bolduc and Jennings ask whether their strategy's $\log_2 m$ ebits can be reduced while preserving the optimal winning probability. The target is the equality
    $$
    \min\{E(S): W_p(S)=\omega_q(n,m,p)\}
    =\log_2\!\left(\frac{m}{\gcd(n,m)}\right).
    $$
    Give a strategy attaining both the quantum value and the specified entropy, and a matching entropy lower bound for every strategy attaining the quantum value. In particular, the original strategy uses the least possible entanglement exactly when $\gcd(n,m)=1$.

## Source or original work

    Will Bolduc and Michael Jennings, Quantum Coloring Games on Complete Graphs, version one of the preprint, Section Five, subsection One, second paragraph, printed page twenty-eight.

## Definitions and assumptions

    Let $n,m$ be natural numbers with $2\le m<n$. Let $p$ be real with $0<p<1$ and
    $$
    \frac{2n-m}{(m+2)n-2m}\le p.
    $$
    This is the nontrivial parameter range where the authors prove their displayed strategy optimal over all finite-dimensional quantum strategies, including the threshold itself.
    
    Alice and Bob receive an ordered pair $(x,y)\in [n]^2$ where $[r]=\{0,\ldots,r-1\}$. The referee assigns probability $p/n$ to each diagonal pair and $(1-p)/(n(n-1))$ to each off-diagonal pair. A pure strategy uses a normalized bipartite pure state in arbitrary finite-dimensional complex local Hilbert spaces, and they do not communicate after receiving their inputs. Each player uses a complete projective measurement with outcomes in $[m]$, selected according to that player's own input. Zero projectors are allowed. The probability of outputs $a,b$ on input $x,y$ is $\langle\psi|(A_x^a\otimes B_y^b)|\psi\rangle$. They win exactly when $(x=y)\iff(a=b)$. The paper allows shared randomness. An input-independent mixture averages the winning probabilities of its pure strategies, so the pure strategies suffice for the value.
