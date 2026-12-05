# Error identity

For all real `w`, `tf`, `k`, `b`, `docLen` and `avgLen` with nonzero
denominator `tf + k * bm25LengthNorm b docLen avgLen ≠ 0`, writing
`C = bm25LengthNorm b docLen avgLen`, the BM25 term score differs from `w` by
`w * k * (tf - C) / (tf + k * C)`.
