# Maximum tolerated allele count

**Maximum tolerated allele count** (Whiffin et al. 2017, Materials and Methods and
Supplementary Methods): for a reference sample of `n` chromosomes and a population allele
frequency `q ≥ 0`, the smallest count `c` with `P(Poisson(n · q) ≤ c) ≥ 0.95`, the upper
one-sided `95%` point of the Poisson law of mean `n · q` (R's `qpois(0.95, n * q)`; such a `c`
exists by `maxCredibleAF_spec`). It is defined for every real `q` as the infimum of the counts `c`
with `poissonCDF (n · q) c ≥ 0.95`, where `poissonCDF x c = ∑_{j ≤ c} e^{-x} · x^j / j!` is
`P(Poisson(x) ≤ c)` for `x ≥ 0`.
