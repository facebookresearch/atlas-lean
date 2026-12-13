# Resistant lineages without migration

For parameters in the ranges of `Params.IsValid`
with migration rate `v = 0`, dummy variables `x ∈ [0, 1]⁴` with `x_{1j} = 0`, and a solution
`F` of the backward equations from `x`, `F_{1j}(t)` is the extinction probability by time
`t ≥ 0` of the linear birth–death process with birth rate `b_{1j}` and death rate `α_j`
(`LinearBirthDeath.extinctionProb`).

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Generating function approach", Eq. (4) (the equations of `F_{10}` and `F_{11}` at `v = 0`).
