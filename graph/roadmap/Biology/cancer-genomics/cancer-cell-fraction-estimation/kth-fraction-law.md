# Law of the eventual fraction of the `k`-th surviving passenger

**Law of the eventual fraction of the `k`-th surviving passenger** in Bozic, Gerold and
Nowak's approximation. For a natural `k` and real `u, δ`, the mixture of the measures
`fractionKernel δ z` over `z` distributed by the gamma law of shape `k` and rate `u`. In that
approximation the population size `z` at which the `k`-th surviving passenger arises, taken as
the number of other cells beside it, is the `k`-th point of a Poisson process of rate `u` on
`[0, ∞)` (the source's `[0, M]` with `M` large), which for `k ≥ 1` and `u > 0` has this gamma
law (`IsPoissonProcess.hasLaw_hittingTime`), and given `z` the passenger's eventual fraction has
the law `fractionKernel δ z`. For `k ≥ 1`, `u > 0` and `0 < δ ≤ 1` it is a probability measure
(`isProbabilityMeasure_kthFractionLaw`).
