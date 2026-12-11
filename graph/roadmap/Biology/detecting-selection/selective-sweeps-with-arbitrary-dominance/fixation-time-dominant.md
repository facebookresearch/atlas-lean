# Length of a dominant sweep

Let `h = 1`. For every sample space `Ω` and every family of
filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such that, for every `α > 0`,
`X_α` solves the martingale problem for `conditionedSweepDrift α 1` with `X_α 0 = 0` almost
surely, the fixation times `T*_α = fixationTime X_α` satisfy, as `α → ∞`,

`E[T*_α] - π^{3/2} / (2 √α) ~ 3 log α / (2α)`,

and there is `c''' > 0` with `V[T*_α] ~ c''' / α`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Theorem 3, item 2, equation (4.3).
