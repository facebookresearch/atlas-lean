# Leaf insertion into a list of edges

For edges given as (young age, old age) pairs and a
leaf `x = (d, (k, t))` with date `d`, edge index `k` and attachment age `t`: remove edge `k`,
say `(a, b)`, and append the three edges `(a, t)`, `(t, b)` and `(d, t)`. An index beyond the
list reads the edge `(0, 0)`.
