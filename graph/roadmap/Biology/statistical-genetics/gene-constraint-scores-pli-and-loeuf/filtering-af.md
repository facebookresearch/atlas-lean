# Filtering allele frequency

**Filtering allele frequency** of a variant observed `k` times among `n` chromosomes
(Whiffin et al. 2017, Supplementary Methods, "Description of the filtering allele frequency"):
the supremum of the population allele frequencies `f ≥ 0` with `maxToleratedCount n f < k`, the
frequencies at which the observed count exceeds the maximum tolerated count. It depends on `n`
and `k` only, not on a disorder. For `n > 0` and `k > 0` the supremum is attained, and the value
is the exact lower one-sided `95%` confidence bound for the true frequency
(`maxCredibleAF_spec`, `filteringAF_succ`). The value is `0` when `k = 0` (no frequency
qualifies) and when `n = 0` and `k > 0` (every `f ≥ 0` qualifies), as `sSup` of an empty or
unbounded set of reals is `0`.
