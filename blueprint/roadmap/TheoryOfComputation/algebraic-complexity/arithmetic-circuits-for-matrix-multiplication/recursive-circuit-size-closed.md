# Division-free identity for the size

For every field $F$, natural numbers $q$ and $k$,
and list of $t$ rank-one trilinear terms on $q \times q$ matrix coordinates, the recursive circuit
size $C(k)$ satisfies, over $\mathbb{Z}$,
$(t - q^2)\,C(k) + 6 t q^2 q^{2k} = (t - q^2 + 6 t q^2)\,t^k$.

The identity determines $C(k)$ only when $t \ne q^2$. When $t = q^2$ both sides equal
$6 t q^2 q^{2k}$ and the identity says nothing about $C(k)$; that case is
`recursiveCircuit_size_of_length_eq`.
