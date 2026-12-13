# Jacobian matrix of the breeding-site control game

At the state `x = (L_v, A_v, w)`, the
matrix with rows `(-(r b A_v) / K_v(w) - (νL + μL), r b (1 - L_v / K_v(w)),
-(r b A_v L_v (Kmax - Kmin)) / K_v(w)²)`, `(νL, -μA, 0)` and
`(0, k w (1 - w) rd m, k (1 - 2 w) (-rc + rd m A_v))`. Where `K_v(w) ≠ 0` it is the matrix of the
derivative of `vectorField p` at `x` (`hasFDerivAt_vectorField`).
