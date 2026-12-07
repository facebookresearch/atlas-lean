# `ψ` inverts `archimedeanCopula ψ` below `ψ(0)`

Let `ψ : ℝ → ℝ` be continuous and strictly
decreasing on `(0, 1]` with `ψ(1) = 0`, and let `ψ(0) = lim_{t → 0⁺} ψ(t)`, finite or `+∞`. Let
`u, v ∈ (0, 1]` satisfy `ψ(u) + ψ(v) < ψ(0)`, that is `ψ(u) + ψ(v) < ψ(w)` for some `w ∈ (0, 1]`.
Then `archimedeanCopula ψ u v = ψ^{[-1]}(ψ(u) + ψ(v))` lies in `(0, 1]` and
`ψ(archimedeanCopula ψ u v) = ψ(u) + ψ(v)`: on this region, `archimedeanCopula ψ u v` is
`ψ^{-1}(ψ(u) + ψ(v))` for the inverse of `ψ` on `(0, 1]`.

## Sources

- C. Czado and I. Van Keilegom, *Dependent censoring based on parametric copulas*, Biometrika 110 (2023), checked against the open-access preprint arXiv:2104.06872: Section 3, the definition of the pseudo-inverse of a generator after equation (3.1); the statement for any `ψ` that is continuous and strictly decreasing on `(0, 1]` is original to this formalization.
