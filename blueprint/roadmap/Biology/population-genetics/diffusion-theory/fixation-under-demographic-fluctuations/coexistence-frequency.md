# Coexistence frequency

**Coexistence frequency** `p* = a c (b - d) / (a c (b - d) + b d (c - a))` of the
competitive Lotka–Volterra system with inverse competition strengths `a, b, c, d`
(Czuppon and Traulsen 2018, Section 2), with Lean's convention `t / 0 = 0`. If `a, b, c, d`
are nonzero, `b ≠ d`, and the per-capita competition rates `x / a + y / b` and
`x / c + y / d` of the two types agree at a point with `x, y > 0`, as they do at an interior
equilibrium of the deterministic system with common birth and death rates (their Eq. (3)),
then `p*` is the mutant frequency `x / (x + y)` there (`coexistenceFrequency_eq_of_rate_eq`,
`coexistenceFrequency_eq_of_isEquilibrium`).
