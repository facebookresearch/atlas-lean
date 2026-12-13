# The weight of a triangular buyer

For a pair `(v, q)` of reals,
`wgt (v, q) = log(1 + vq / (1 - q))`, with Lean's real division (`x / 0 = 0`) and logarithm
(`log x = log |x|` for `x ≠ 0`, `log 0 = 0`).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Section 3.2, constraint (C3.2).
