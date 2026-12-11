# Chord bound for the lower-quantile curve

Let `μ` be a probability law whose curve
`q ↦ q * cdfQuantile μ (1 - q)` is concave on `(0, 1]`, let `0 < q ≤ 1`, and let
`0 ≤ p < cdfQuantile μ (1 - q)`. Then
`q * cdfQuantile μ (1 - q) * (1 - acceptProb μ p) ≤ (1 - q) * p * acceptProb μ p`. The curve is
`0` at `q = 1` by the convention `cdfQuantile μ 0 = 0`, so no nonnegativity of the law is
needed; that convention understates the curve at `q = 1` for a law bounded away from zero.
