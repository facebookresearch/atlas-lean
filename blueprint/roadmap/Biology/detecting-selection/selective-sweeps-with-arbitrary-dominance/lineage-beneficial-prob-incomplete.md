# A single lineage in an incompletely dominant sweep

Let `0 < h < 1`, `κ > 0` and let
the recombination rates `ρ_α` satisfy `ρ_α log α / α → κ` as `α → ∞`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, write `T*_α = fixationTime X_α`. The probability that a lineage
sampled in the beneficial background at the end of the sweep is there at its start, the mean
over `μ_α` of `lineageBeneficialProb ρ_α T*_α X_α T*_α`, tends to `exp (-κ / h)`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Theorem 4, equation (4.5).
