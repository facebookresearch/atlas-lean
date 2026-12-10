# Theorem 1, library benchmarks

Over finite families of independent regular probability laws
on `[0, ∞)` with `0 < AP`, the ratios `(SPM / AP).toReal` have least upper bound
`cStar = 2 + ∫₁^∞ (1 - e^{-Q(x)}) dx`. The clause `AP < ⊤` in `benchmarkRatios` holds automatically
(`anonymousPricingBenchmark_lt_top_of_isRegular`). The bound is a supremum: every family has ratio
at most `cStar`, and families come within any `ε > 0` (`exists_benchmark_family`); attainment is
not claimed.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Theorem 1.
