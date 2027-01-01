# Bertini’s theorem for linear systems without base points in characteristic zero

Let $k$ be an algebraically closed field of characteristic zero, $X$ a smooth variety over $k$, not necessarily connected, $\mathcal L$ a line bundle on $X$, and $W \subset H^0(X, \mathcal L)$ a finite-dimensional vector space of sections without a common zero. For $s \in W$ let $H_s$ be the scheme of zeros of $s$. Then there is a nonempty Zariski open set $U \subset W$ such that for all $s \in U$

1. $H_s$ is empty or smooth over $k$ and of codimension $1$ in $X$ at each of its points.

Let $D$ be a [simple normal crossing divisor](simple-normal-crossing-divisor.md) on $X$. Then $U$ can be chosen such that for all $s \in U$ also

2. for each stratum $Z$ of $D$, a connected component of an intersection of components of $D$, the scheme $H_s \cap Z$ is empty or smooth over $k$ and of codimension $1$ in $Z$, and
3. $H_s + D$ is a simple normal crossing divisor.

The scheme $H_s$ can be disconnected. In characteristic $p > 0$ the first statement fails: the sections $x^p$ and $y^p$ of $\mathcal O(p)$ on $\mathbb P^1$ have no common zero, and every nonzero linear combination of them is the $p$-th power of a linear form.

## Depends on

- [Simple normal crossing divisor](simple-normal-crossing-divisor.md)

## Proof depends on

- [Simple normal crossing divisor](simple-normal-crossing-divisor.md)
- [Stalks of smooth schemes over a regular ring are regular](../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [Irreducible components of smooth schemes are open and closed](../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-clopen-of-mem-irreducible-components-2.md)
- [The smooth locus](../../RingTheory/algebras-and-differentials/the-smooth-locus/README.md): the smooth locus of a finitely presented algebra is open

## Expansion

A good expansion studies the variety of the pairs $(x, s)$ with $s(x) = 0$, which is a vector bundle over $X$, and its projection to $W$, whose fibers over a dense open set are smooth because the characteristic is zero. The other two statements follow from the first one for the strata of $D$.

## Sources

- S. L. Kleiman, "Bertini and his two fundamental theorems", arXiv:alg-geom/9704018 (version 1), <https://arxiv.org/abs/alg-geom/9704018v1>, §4, Theorem 4.1, p. 16 (not read; unverified), for the first statement.

The form given here and its proof are derived here.
