# The null `p` values are super-uniform:

`F(t) ≤ t` for `t ∈ [0, 1]` for the exact null
distribution function `F = expectedCDF`. A count with a Poisson law has an upper-tail `p` value
with `P(p ≤ t) ≤ t`
(`MathlibExt.Probability.Statistics.ExactTests.isValidPValue_upperTailPValue`), with equality
exactly at `t = 0` and at the attainable values of `p`; between them the inequality is strict, as
the law has atoms.
