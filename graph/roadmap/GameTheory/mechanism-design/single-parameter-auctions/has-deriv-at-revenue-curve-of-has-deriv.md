# The slope of the revenue curve at a price with a positive density

For a probability
law, let `I` be an open interval on which the acceptance probability `S(p) = μ [p, ∞)` has
derivative `-g(p)` with `g(p) > 0`. Then for every `p ∈ I`, at the quantile `q = S(p)`:

* the quantile price is `p`, that is, `v(q) = p`;
* the quantile price has derivative `-1/g(p)`, the inverse-function step `v'(q) = -1/g(v(q))`;
* the revenue curve `P(q) = q v(q)` has derivative `p - S(p)/g(p)`, the virtual value at `p`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §2.3, where for regular laws the virtual value at `r(q)/q` is stated to be the right derivative of the revenue-quantile curve; Myerson, “Optimal auction design”, 1981, (5.1), for the virtual value.
