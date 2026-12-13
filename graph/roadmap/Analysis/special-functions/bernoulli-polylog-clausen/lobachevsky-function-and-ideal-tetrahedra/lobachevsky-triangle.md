# Lobachevsky Triangle

The signed Lobachevsky triangle function of three points `a, b, c` of `ℂ`: the sum of `Л` of the
arguments of the three vertex ratios `(c - a)/(b - a)`, `(a - b)/(c - b)` and `(b - c)/(a - c)`
(`MathlibExt.Complex.triangleShape`). For a counterclockwise triangle it is `Л` summed over the
angles of the triangle (`Complex.lobachevskyTriangle_eq_of_isCCW`); exchanging the last two vertices
changes its sign (`Complex.lobachevskyTriangle_swap`), and with `Complex.lobachevskyTriangle_cyclic`
so does every transposition.
