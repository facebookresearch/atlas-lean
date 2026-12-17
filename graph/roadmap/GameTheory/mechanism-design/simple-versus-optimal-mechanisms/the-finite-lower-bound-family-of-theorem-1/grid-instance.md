# The grid instance

For reals `b`, `δ` and `n : ℕ`,
`gridInstance b δ n = gridTri 0 [b, b - δ, …, b - n δ]`: the buyers `(vₖ, qₖ)` with
`vₖ = b - k δ` and `qₖ = (Rgap vₖ - Rgap vₖ₋₁) / (vₖ + Rgap vₖ - Rgap vₖ₋₁)` for `k = 0, …, n`,
where `Rgap v₋₁` is read as `0`. It is a `Valid` list of triangular laws when `0 < δ` and
`1 < b - n δ` (`valid_gridInstance`).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Example 1 (Section 3.3), with general `a`, `b` and `n + 1` buyers.
