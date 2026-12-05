# The identity of the cube for bilinear maps

Let $R$ be a commutative semiring, $M$ and $N$
be $R$-modules, and $P$ an $R$-module whose additive group is an abelian group. For an
$R$-bilinear map $B \colon M \times N \to P$ and $x \in M^3$, $y \in N^3$, the alternating sum
$\sum_{I \subseteq \{1, 2, 3\}} (-1)^{\# I} \, B(x_I, y_I)$ vanishes, where
$x_I = \sum_{i \in I} x_i$ and $y_I = \sum_{i \in I} y_i$; see `AddMonoidHom.cube_identity`.
