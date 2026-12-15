# Interior concavity and virtual values

Let `S(p) = μ [p, ∞)` for a probability law μ. On
an open interval `I`, assume `S` has derivative `-g(p)` with `g(p) > 0` at every `p ∈ I`, and
assume the image `S(I)` contains `(0, 1)`. The raw revenue curve is concave on the open quantile
interval `(0, 1)` exactly when `p ↦ p - S(p)/g(p)` is nondecreasing on `I`. This declaration
makes no claim at the endpoints.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §§2.2–2.3, define regularity by a nondecreasing virtual value and state, as a standard fact, that it is equivalent to a continuous concave revenue-quantile curve on `[0, 1]`. This interior form, for a positive derivative of the acceptance probability, is proved here.
