# The slope is the virtual value, half-line case

Let `μ` be a probability law and `g` a
function continuous on `[a, ∞)` and positive on `(a, ∞)`, with acceptance probability
`S(p) = 1 - ∫_a^p g` for `p ≥ a`. No moment of `μ` is assumed. Then for every quantile
`q ∈ (0, 1)` the quantile price `v(q)` exceeds `a`, sells with probability exactly `q`, and the
revenue curve has derivative `P'(q) = v(q) - (1 - ∫_a^{v(q)} g) / g(v(q))`, Myerson's virtual
value at `v(q)`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the right derivative of the revenue-quantile curve. The two-sided derivative from a density, without assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the virtual value.
