# The slope is the virtual value, compact case

Let `μ` be a probability law and `g` a
function continuous on `[a, b]`, `a < b`, and positive on `(a, b)`, with `∫_a^b g = 1` and
acceptance probability `S(p) = 1 - ∫_a^p g` for `p ∈ [a, b]`. Then for every quantile
`q ∈ (0, 1)` the quantile price `v(q)` lies in `(a, b)`, sells with probability exactly `q`, and
the revenue curve has derivative `P'(q) = φ(v(q))`, where `φ` is Myerson's virtual value
`φ(p) = p - (1 - ∫_a^p g)/g(p)`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the right derivative of the revenue-quantile curve. The two-sided derivative from a density, without assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the virtual value.
