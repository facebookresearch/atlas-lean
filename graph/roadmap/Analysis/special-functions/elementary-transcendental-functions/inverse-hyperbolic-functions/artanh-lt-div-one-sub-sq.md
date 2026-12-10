# Strict geometric upper bound for `artanh`

If `0 < x < 1`, then
`artanh x < x / (1 - x ^ 2)`.

## Sources

- derived here, from the series `artanh x = ∑ x ^ (2k + 1) / (2k + 1)` behind `artanh_le_div_one_sub_sq`, compared termwise with `∑ x ^ (2k + 1)` and strictly at the term in `x ^ 3`.
