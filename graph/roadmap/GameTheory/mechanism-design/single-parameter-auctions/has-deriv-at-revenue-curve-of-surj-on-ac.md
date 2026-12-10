# The virtual-value slope at every interior quantile

Let `S(p) = μ [p, ∞)` for a
probability law μ. On an open interval `I`, assume `S` has derivative `-g(p)` with `g(p) > 0`
at every `p ∈ I`, and assume the image `S(I)` contains `(0, 1)`. For each `0 < q < 1`, its
quantile price `v` belongs to `I`, it sells with probability `q`, and the raw revenue curve has
derivative `v - q/g(v)` there.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the right derivative of the revenue-quantile curve. The two-sided derivative from a density, without assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the virtual value.
