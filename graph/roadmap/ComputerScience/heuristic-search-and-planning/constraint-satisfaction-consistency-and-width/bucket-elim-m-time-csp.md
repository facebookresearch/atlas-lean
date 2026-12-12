# Charged-time bound

For every elimination order `order`, every total
assignment `x`, and every natural `k` bounding each domain size,
`bucketElimM`'s running time on the compiled OR/AND factors is at most
`(m + 2n) * k ^ (w + 1) + (m + n)`, where `n` is the number of variables,
`m` is the number of listed arcs (length of the arc list), and `w` is the
induced width of `P`'s constraint graph along this very order. Source:
Dechter (1999), Theorem 2 (p. 46), gives the asymptotic bound
`O(n exp(w*(d)))`; the explicit operation bound is derived here.
