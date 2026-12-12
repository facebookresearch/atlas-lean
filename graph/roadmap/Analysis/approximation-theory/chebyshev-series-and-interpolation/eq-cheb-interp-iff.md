# Characterization of the Chebyshev interpolant

A polynomial is `chebInterp f n`
exactly when its degree is at most `n` (including the zero polynomial) and it has
value `f (Chebyshev.node n j)` at each of the `n + 1` Chebyshev nodes.
