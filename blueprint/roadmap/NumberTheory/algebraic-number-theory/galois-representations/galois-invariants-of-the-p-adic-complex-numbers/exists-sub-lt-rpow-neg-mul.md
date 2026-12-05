# The Ax–Sen lemma in characteristic `0`

**The Ax–Sen lemma in characteristic `0`** (Fontaine–Ouyang, Proposition 4.3, p. 89, written
multiplicatively). Let `L` be an algebraically closed field of characteristic `0`, algebraic over a
field `E`, and `v : Valuation L ℝ≥0` with `v (σ x) = v x` for all `σ ∈ Gal(L / E)` and `x ∈ L`.
Let `p` be a prime with `v p < 1`. Let `α ∈ L` and `r > 0` with `v (α' - α) ≤ r` for every root
`α'` of `minpoly E α` in `L`. Then there is `a ∈ E` with
`v (α - a) < v p ^ (-p / (p - 1) ^ 2) * r`.

With the additive valuation `w = -log v` and `r` the largest `v (α' - α)`, which is positive when
`α ∉ E` (`Valuation.pos_of_forall_conj_le`), this is
`w(α - a) > Δ_E(α) - p / (p - 1)² · w(p)`, (4.3) of the source.
