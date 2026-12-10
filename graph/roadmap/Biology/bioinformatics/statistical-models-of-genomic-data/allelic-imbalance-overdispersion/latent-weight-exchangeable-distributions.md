# Exchangeable weight: closed form and exchangeable component

Let `ι` and `𝒳` be finite,
`ℰ` the exchangeable distributions on the words `ι → 𝒳`, and `[x]` the orbit of a word `x` under
the permutations of the coordinates (`coordOrbit x`). For every distribution `P` on `ι → 𝒳`,
`λ_ℰ(P) = ∑_x min_{y ∈ [x]} P y = ∑_{z ∈ [𝒳^ι]} |z| · min_{x ∈ z} P x`,
the first sum over all words and the second over the set `[𝒳^ι]` of orbits. If `λ_ℰ(P) > 0`,
exactly one exchangeable `Q` satisfies `λ_ℰ(P) * Q x ≤ P x` for every word `x` (the exchangeable
component of `P`), namely `Q x = min_{y ∈ [x]} P y / λ_ℰ(P)`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 3.2, stated there for `|ι| > 1` and `|𝒳| > 1`.
