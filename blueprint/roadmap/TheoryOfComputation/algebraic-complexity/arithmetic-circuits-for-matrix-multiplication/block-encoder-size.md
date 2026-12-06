# Size of the block encoder

For every field $F$, natural numbers $q$ and $k$, and list of
$t$ rank-one trilinear terms on $q \times q$ matrix coordinates, the block encoder at level $k$
has exactly $4 t q^{2(k+1)}$ gates. It forms a separate linear combination of $q^2$ input entries
for each term, each of the two input matrices and each of the $q^{2k}$ entries of a
$q^k \times q^k$ block, charged two gates per (output, source) pair.
