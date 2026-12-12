# Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue

Let `ι` be a finite set of at least two nodes, `wS` and `wA` matrices with nonnegative entries
such that the two-layer network `(wS, wA)` is M-connected, and `β > 0`, `δ > 0`, `κ ≥ 0`. Write
`τ = β / δ`, `κ̄ = κ / β` and `F = thresholdMap wS wA κ̄`, and call `(p, q)` a state when
`p i ≥ 0`, `q i ≥ 0` and `p i + q i ≤ 1` for every node `i`. Then:

1. every equilibrium state of the mean-field AC-SAIS equations has `p = 0` or `p i > 0` for every
   `i`, and one with `p i > 0` for every `i` satisfies
   `p i / (1 - p i) = τ (κ̄ + 1) (wA p) i (wS p) i / (κ̄ (wS p) i + (wA p) i)`;
2. `F` maps the nonnegative cone into itself and is positively homogeneous of degree one and
   concave there, and there are `z` with positive entries and `∑ i, z i ^ 2 = 1` and `μ > 0` with
   `F z = μ • z`, such that every `z'` with positive entries, `∑ i, z' i ^ 2 = 1` and
   `F z' = μ' • z'` has `z' = z` and `μ' = μ`;
3. an equilibrium state with `p i > 0` for every `i` exists if and only if
   `τ > 1 / ((κ̄ + 1) μ)`;
4. for every `c > 0` and every `z₀` with positive entries and `∑ i, z₀ i ^ 2 = 1`, the iteration
   `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`, `z 0 = z₀`, with `‖·‖₂` the
   Euclidean norm, converges to `z`;
5. if `κ = 0`, then `wS z = μ • z` and every complex root `ν` of `det (ν - wS)` has `|ν| ≤ μ`;
6. there are `r > 0` and `v` with positive entries such that `wA v = r • v` and every complex root
   `ν` of `det (ν - wA)` has `|ν| ≤ r`, and `1 / ((κ̄' + 1) μ') → 1 / r` as `κ̄' → ∞`: for every
   `ε > 0` there is `K` such that `|1 / ((κ̄' + 1) μ') - 1 / r| < ε` whenever `κ̄' ≥ K` and
   `thresholdMap wS wA κ̄' z' = μ' • z'` for some `z'` with positive entries.

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, IEEE Transactions on Network Science and Engineering 6 (2019), Lemma 4, Theorem 6, Corollary 1 and Section 5.2, with the threshold of Corollary 1 as `1 / ((κ̄ + 1) μ)`.
