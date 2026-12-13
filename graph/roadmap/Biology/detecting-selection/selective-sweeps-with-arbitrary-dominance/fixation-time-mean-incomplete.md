# Mean length of an incompletely dominant sweep

Let `0 < h < 1`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, the fixation times `T*_α = fixationTime X_α` satisfy

`E[T*_α] = (log (2α) + γ + (2 - 3h) log h + (3h - 1) log (1 - h)) / (α h (1 - h)) + o(1 / α)`

as `α → ∞`, with `γ` the Euler–Mascheroni constant.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Theorem 3, item 1, equation (4.2); O. van Herwaarden and N. van der Wal, *Extinction time and age of an allele in a large finite population*, Theor. Popul. Biol. 61 (2002) 311–318.
