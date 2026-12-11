# Background SD

The Bessel-corrected sample standard deviation `sd_b v = √(∑_b (v_b - mean_b v)^2 / (B-1))`
over background sets, with the mean as `Finset.expect`: R's `sd` convention used by
chromVAR/g-chromVAR, i.e. the square root of ATLAS's `sampleVarUnbiased`
(`MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div`). Meaningful for
`2 ≤ B` with a positive value (required by `gchromVAR` as `hB` and `hsd`).
