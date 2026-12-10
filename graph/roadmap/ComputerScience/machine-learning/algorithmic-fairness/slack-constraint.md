# The constraint with a given index

For a task metric `d`, a classifier `M` and slack
values `t`, `slackConstraint d M t c` is the linear constraint with index `c : SlackCon V O`:
`0 ≤ M x a`, `∑ a, M x a = 1`, `M x a - M y a ≤ t x y a`, `M y a - M x a ≤ t x y a` or
`∑ a, t x y a ≤ 2 * d x y`.
