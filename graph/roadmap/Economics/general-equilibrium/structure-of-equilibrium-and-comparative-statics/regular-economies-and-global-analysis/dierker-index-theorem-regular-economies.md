# Dierker's index theorem for regular economies

Let $f_1, \dots, f_m$ be smooth demand functions as in [smooth regular exchange economy](smooth-regular-exchange-economy.md) and let $\omega \in \Omega$ be a regular economy. Then

$$
\sum_{p \in E(\omega)} \operatorname{index}_\omega(p) = 1, \qquad \operatorname{index}_\omega(p) = \operatorname{sign} \det\bigl(-J_\omega(p)\bigr).
$$

In particular:

1. the number of equilibrium prices of $\omega$ is odd, so $E(\omega)$ is nonempty;
2. if $\det\bigl(-J_\omega(p)\bigr) > 0$ for every $p \in E(\omega)$, then $\omega$ has exactly one equilibrium price.

## Remarks

Consequently a regular economy has an odd number of equilibria, and it has a unique equilibrium whenever every equilibrium has positive index.

## Expansion

1. *Finiteness.* By Debreu's theorem, a regular economy has finitely many equilibria, so the sum is finite.
2. *Outward field.* In numeraire coordinates $\hat{p} \in \mathbb{R}^{\ell - 1}_{++}$ the map $-\hat{Z}$, the first $\ell - 1$ coordinates of $-Z_\omega(\hat{p}, 1)$, has the equilibria as its zeros, and regularity makes its derivative $-J_\omega$ invertible at each of them. The boundary condition makes the excess demand for the cheapest commodities large and positive near the relative boundary of the price simplex, so $-\hat{Z}$ points outward there.
3. *Index sum.* A good expansion uses the boundary condition and Walras's law to construct a compact convex set $K$ containing all equilibria and an interior point $c$ of $K$ with $\langle -\hat{Z}(\hat{p}), \hat{p} - c \rangle > 0$ on the boundary of $K$. The index sum of a vector field pointing outward on a compact convex set then gives $\sum \operatorname{sign} \det\bigl(-J_\omega(p)\bigr) = 1$ over the equilibria.
4. *Corollaries.* A finite sum of terms $\pm 1$ that equals $1$ has an odd number of terms; if every term is $+1$, there is exactly one term.

## Depends on

- [Smooth regular exchange economy](smooth-regular-exchange-economy.md)

## Proof depends on

- [Debreu's generic finiteness theorem for regular economies](debreu-regular-economies-finiteness.md)
- [Index sum of a vector field pointing outward on a compact convex set](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/index-sum-of-outward-vector-field-on-convex-set.md)

## Sources

- Egbert Dierker, "Two Remarks on the Number of Equilibria of an Economy", *Econometrica* 40(5):951–953, 1972, [doi:10.2307/1912091](https://doi.org/10.2307/1912091).
