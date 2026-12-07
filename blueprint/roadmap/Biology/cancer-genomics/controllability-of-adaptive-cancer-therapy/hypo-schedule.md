# Hypofractionated schedule

The schedule of `N` fractions whose first `K = minDoseCount N`
doses are `d_min`, whose next dose is `d* = intermediateDose N` and whose remaining doses are
`d_max`; when `K ≥ N` every dose is `d_min`. This is the dose vector
`(d_min, …, d_min, d*, d_max, …, d_max)`, with no intermediate dose when `d* = d_max`.

## Sources

- Fernández and Fernández, arXiv:2102.08237, (22)–(23), Theorem 8 ii) and iii).
