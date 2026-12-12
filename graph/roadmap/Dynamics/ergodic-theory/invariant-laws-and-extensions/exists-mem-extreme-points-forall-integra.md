# Bauer maximum principle for probability measures

Let `X` be a topological space with
`HasOuterApproxClosed` (for example a pseudo-metrizable space) and its Borel σ-algebra, and let `s`
be a nonempty set of probability measures on `X` that is compact for the topology of weak
convergence (as a subset of `ProbabilityMeasure X`). Then for every bounded continuous
`h : X → ℝ` there is an extreme point `μ` of `s` (for convex combinations with `ℝ≥0∞`
coefficients) with `∫ h dν ≤ ∫ h dμ` for all `ν ∈ s`.

The proof is that of the Krein–Milman lemma (`IsCompact.extremePoints_nonempty`), run inside the
set of maximizers, with the separation of two distinct probability measures by a bounded
continuous function in place of the Hahn–Banach theorem.

## Sources

- derived here, after H. Bauer, *Minimalstellen von Funktionen und Extremalpunkte*, Arch. Math. 9 (1958), 389–393, whose principle concerns compact convex sets of locally convex spaces.
