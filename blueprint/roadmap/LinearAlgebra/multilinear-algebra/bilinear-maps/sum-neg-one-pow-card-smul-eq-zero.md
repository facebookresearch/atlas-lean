# The identity of the cube for biadditive maps, for any number of variables

Let $M$ and
$N$ be commutative monoids and $P$ an abelian group, all written additively,
$B \colon M \times N \to P$ a biadditive map, $\iota$ a finite set with more than two elements,
and $x \in M^\iota$, $y \in N^\iota$. For $I \subseteq \iota$ write $x_I = \sum_{i \in I} x_i$
and $y_I = \sum_{i \in I} y_i$. Then

$$\sum_{I \subseteq \iota} (-1)^{\# I} \, B(x_I, y_I) = 0.$$

By biadditivity the sum is $\sum_{i, j} c_{ij} \, B(x_i, y_j)$, where $c_{ij}$ is the
alternating sum of $(-1)^{\# I}$ over the $I$ containing $\{i, j\}$, which vanishes because the
complement of $\{i, j\}$ is nonempty.
