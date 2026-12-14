# Fits

Test a proposed center `s`. For MEDIAN, `t` can be split into row budgets so that each row
is within its share of `s`: some `0 ≤ b ≤ t` puts the first row within `b` of `s` and the rest
fit with `t - b`. For CLOSEST, every row is within `t` of `s`. Repeated rows count
separately.
