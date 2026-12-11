# The rescaled recessive sweep duration converges to the explosion time

Let `h = 0`.
For every sample space `Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α`
and processes `X_α` such that, for every `α > 0`, `X_α` solves the martingale problem for
`conditionedSweepDrift α 0` with `X_α 0 = 0` almost surely, and for every sample space `Ω'`,
filtration `𝒢`, probability measure `ν` and process `Y` solving `IsExplodingSolution 𝒢 ν Y`
with `Y 0 = 0` almost surely, `√α T*_α` converges in distribution to `T_Y*` as `α → ∞`, where
`T*_α = fixationTime X_α` and `T_Y* = explosionTime Y`: for every bounded continuous
`g : ℝ → ℝ`, `E[g (√α T*_α)] → E[g (T_Y*)]`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Lemma 6.3, equation (6.9).
