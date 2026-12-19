# Euler topological constraint on disclination charges in curved two-dimensional crystals

Every triangulation of a closed oriented surface $\Sigma$ of genus $g$ satisfies $\sum_v (6 - z_v) = 12(1 - g)$, fixing the total topological disclination charge to $6\chi(\Sigma)$ and forcing at least twelve five-fold disclinations on any sphere triangulation with coordination numbers $z_v \ge 5$.

**Theorem (Euler–Poincaré disclination charge sum rule).** Let $\mathcal{T} = (V, E, F)$ be a finite triangulation of a closed, connected, oriented surface $\Sigma$ of genus $g \in \mathbb{N}$ (so every face is a triangle, $3|F| = 2|E|$, and Euler's formula gives $|V| - |E| + |F| = \chi(\Sigma) = 2(1 - g)$). Denote the coordination number (vertex degree) of each vertex $v \in V$ by $z_v \ge 3$, and define its **topological disclination charge** by $q_v = 6 - z_v \in \mathbb{Z}$ (with angular deficit $s_v = \frac{\pi}{3} q_v$).

**1. (Exact charge sum rule.)**

$$
\sum_{v \in V} (6 - z_v) = 6 \chi(\Sigma) = 12(1 - g), \qquad \sum_{v \in V} s_v = 2\pi \chi(\Sigma).
$$

**2. (Minimum disclinations on a sphere.)** On a topological sphere ($g = 0$, $\chi = 2$), $\sum_{v \in V} (6 - z_v) = 12$. In particular, if every vertex has coordination $z_v \ge 5$, there must be at least $12$ vertices with $z_v = 5$ (and if all vertices have $z_v \in \{5, 6\}$, there are exactly $12$ five-fold disclinations regardless of $|V|$).

## Depends on

- [Generalized Gauss–Bonnet–Chern theorem](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Proof depends on

- [Generalized Gauss–Bonnet–Chern theorem](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/gauss-bonnet-chern-theorem.md)

## Sources

- M. J. Bowick and L. Giomi, "Two-dimensional matter: order, curvature and defects", *Advances in Physics* 58 (2009), 449–563, Section 2.1, Eq. (2), [doi:10.1080/00018730903043166](https://doi.org/10.1080/00018730903043166).
- D. R. Nelson, *Defects and Geometry in Condensed Matter Physics* (Cambridge University Press, 2002), Chapter 9, Section 9.2, [ISBN 978-0-521-00400-8](https://www.cambridge.org/9780521004008).
