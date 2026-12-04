# Size of the block decoder

For every field $F$, natural numbers $q$ and $k$, and list of
$t$ rank-one trilinear terms on $q \times q$ matrix coordinates, the block decoder at level $k$
has exactly $2 t q^{2(k+1)}$ gates. Each of the $q^{2(k+1)}$ output entries is a separate linear
combination of the $t$ per-term results, charged two gates per (output, source) pair.
