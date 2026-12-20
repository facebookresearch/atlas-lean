# Integral cycle class map and Hodge classes

For a smooth complex projective variety $X$ of dimension $n$, the cycle class map sends codimension-$p$ algebraic cycles modulo rational equivalence into the group of integral Hodge classes of bidegree $(p,p)$ in $H^{2p}(X, \mathbb{Z})$.

Let $X$ be a smooth connected complex projective variety of complex dimension $n \ge 0$, and let $0 \le p \le n$. Let $\mathcal{Z}^p(X)$ be the free abelian group on irreducible closed subvarieties $Z \subset X$ of codimension $p$, and let $\mathrm{CH}^p(X) = \mathcal{Z}^p(X) / \sim_{\mathrm{rat}}$ be the $p$-th Chow group of $X$. Every irreducible closed subvariety $Z \subset X$ of codimension $p$ (dimension $d = n - p$) has a canonical orientation on its smooth locus $Z_{\mathrm{reg}}$ and determines a fundamental homology class $[Z] \in H_{2n-2p}(X, \mathbb{Z})$ whose Poincaré dual in $H^{2p}(X, \mathbb{Z})$ is the **cohomology class** $\mathrm{cl}(Z)$.

Extending by $\mathbb{Z}$-linearity and passing to rational equivalence defines the **integral cycle class map**

$$\mathrm{cl} : \mathrm{CH}^p(X) \longrightarrow H^{2p}(X, \mathbb{Z}).$$

By Lelong's theorem on the current of integration along $Z_{\mathrm{reg}}$, $\int_{Z_{\mathrm{reg}}} \alpha = 0$ for every smooth $(r,s)$-form $\alpha$ with $(r,s) \ne (n-p, n-p)$, so the image of $\mathrm{cl}(Z)$ under the coefficient map $H^{2p}(X, \mathbb{Z}) \to H^{2p}(X, \mathbb{C})$ lies in $H^{p,p}(X)$. Define the groups of **integral** and **rational Hodge classes** of codimension $p$ by

$$\mathrm{Hdg}^{2p}(X, \mathbb{Z}) = \ker\!\left(H^{2p}(X, \mathbb{Z}) \to H^{2p}(X, \mathbb{C}) / F^p H^{2p}(X, \mathbb{C})\right),$$

$$\mathrm{Hdg}^{2p}(X, \mathbb{Q}) = H^{2p}(X, \mathbb{Q}) \cap H^{p,p}(X) \subseteq H^{2p}(X, \mathbb{C}).$$

(Note that every torsion class in $H^{2p}(X, \mathbb{Z})$ vanishes in $H^{2p}(X, \mathbb{C})$ and therefore lies automatically in $\mathrm{Hdg}^{2p}(X, \mathbb{Z})$.) The cycle class map factors through $\mathrm{cl} : \mathrm{CH}^p(X) \to \mathrm{Hdg}^{2p}(X, \mathbb{Z})$ and is a ring homomorphism with respect to the intersection product on $\mathrm{CH}^*(X)$ and cup product on $H^{2*}(X, \mathbb{Z})$.

## Depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Chow Group](../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/chow-group.md)
- [Betti cycle realization of Chow groups of complex varieties](../../constructible-sheaves-and-d-modules/betti-cohomology-cycle-classes-and-gysin-maps/betti-cycle-realization/betti-cycle-realization.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)

## Proof depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Chow Group](../../intersection-theory/chow-groups-and-intersection-degrees/geometric-chow/chow-group.md)
- [Betti cycle realization of Chow groups of complex varieties](../../constructible-sheaves-and-d-modules/betti-cohomology-cycle-classes-and-gysin-maps/betti-cycle-realization/betti-cycle-realization.md)
- [Poincaré duality: for a closed R-oriented n-manifold M, α ↦ [M] ⌢ α is an isomorphism H^k(M; R) → H_{n−k}(M; R)](../../../Topology/algebraic-topology/orientation-duality/poincare-duality-theorem.md)

## Sources

- W. Fulton, [*Intersection Theory*](https://doi.org/10.1007/978-1-4612-1700-8), 2nd ed., Ergebnisse der Mathematik 2, Springer, 1998, Ch. 19, §19.1–§19.2, Proposition 19.1.2 and Corollary 19.2.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §11.1–§11.2, Proposition 11.20 and Definition 11.35.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §9.1–§9.2, Proposition 9.21.
