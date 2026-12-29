# Determinant vectors for the n-site phosphorylation system

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive reaction-rate vector $\kappa$, and its [determinant data](n-site-phosphorylation-determinants.md) $D$, $D_j$, $D_{n+j+1}$ and $D_{2n+j+2}$.

For each $1\leq j\leq n$, define a real vector $b^j\in\mathbb{R}^{4n+2}$, indexed by the numbered complexes, by

$$
(b^j)_j=D_j,\quad
(b^j)_{n+j+1}=D_{n+j+1},\quad
(b^j)_{2n+j+2}=D_{2n+j+2},\quad
(b^j)_{3n+j+2}=D,
$$

and $(b^j)_i=0$ for every other $i\in\lbrace1,\dots,4n+2\rbrace$.

For $1\leq a\leq4n+2$, let $e_a$ be the canonical basis vector of $\mathbb{R}^{4n+2}$ whose coordinate at $a$ is $1$ and whose other coordinates are $0$. The vectors are

$$
b^1,\dots,b^n,\quad e_{n+1},e_{2n+2}.
$$

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)
- [Determinant data for the n-site phosphorylation system](n-site-phosphorylation-determinants.md)

## Proof depends on

None.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Section 4.2, coordinate definition of $b^j$ and the canonical vectors in Theorem 4.3. <https://doi.org/10.1007/s11538-011-9685-x>
