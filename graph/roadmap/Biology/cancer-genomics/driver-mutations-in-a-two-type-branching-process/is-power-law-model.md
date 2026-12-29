# Standing assumptions

For a landscape `L` on a finite type of traits and mutation
probabilities `p : ℕ → V → V → ℝ` (`p n = μ^{(n)}`): no edge from a trait to itself, every
trait is the end of a walk from `wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`,
`λ(wt) > 0`, `p n v u ≥ 0` on edges, `∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and
`n^{ℓ(v, u)} p n v u → μ(v, u)` as `n → ∞` for every edge. The source allows `μ(v, u) = 0`; the
condition `μ(v, u) > 0` is added here.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Section 1 and equation (1.1).
