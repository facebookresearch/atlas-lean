# Exponential sheaf sequence and the first Chern class

On any complex manifold $X$, the short exact sequence $0 \to \mathbb{Z}_X \to \mathcal{O}_X \xrightarrow{\exp(2\pi i\,\cdot)} \mathcal{O}_X^* \to 1$ induces a long exact sequence in cohomology whose connecting homomorphism $c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})$ is the first Chern class of holomorphic line bundles.

Let $X$ be a complex manifold of complex dimension $n \ge 0$. Denote by $\mathbb{Z}_X$ the constant sheaf $\mathbb{Z}$, by $\mathcal{O}_X$ the sheaf of holomorphic functions, and by $\mathcal{O}_X^*$ the sheaf of nowhere-vanishing holomorphic functions. Because every nowhere-vanishing holomorphic function on a simply connected open subset $U \subset X$ admits a holomorphic logarithm unique up to $2\pi i\mathbb{Z}$, the sequence of abelian sheaves

$$0 \longrightarrow \mathbb{Z}_X \xrightarrow{\iota} \mathcal{O}_X \xrightarrow{\;f \mapsto \exp(2\pi i f)\;} \mathcal{O}_X^* \longrightarrow 1$$

is exact (equivalently $0 \to \mathbb{Z}_X \xrightarrow{\cdot 2\pi i} \mathcal{O}_X \xrightarrow{\exp} \mathcal{O}_X^* \to 1$). Identifying the group of isomorphism classes of holomorphic line bundles $\mathrm{Pic}(X)$ with $H^1(X, \mathcal{O}_X^*)$, the associated long exact sequence in sheaf cohomology yields

$$H^1(X, \mathbb{Z}) \longrightarrow H^1(X, \mathcal{O}_X) \longrightarrow \mathrm{Pic}(X) \xrightarrow{\;c_1\;} H^2(X, \mathbb{Z}) \xrightarrow{\;j\;} H^2(X, \mathcal{O}_X).$$

1. The connecting homomorphism $c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})$ coincides with the topological first Chern class; for a Hermitian metric $h$ on $L \in \mathrm{Pic}(X)$ with Chern curvature $\Theta(L, h)$, the image of $c_1(L)$ in $H^2_{\mathrm{dR}}(X, \mathbb{C})$ is represented by the closed real $(1,1)$-form $\frac{i}{2\pi}\Theta(L, h)$.
2. When $X$ is compact (in particular, a smooth complex projective variety) and $D$ is a Cartier divisor on $X$, the Poincaré–Lelong formula identifies $c_1(\mathcal{O}_X(D))$ in $H^2(X, \mathbb{Z})$ with the fundamental cohomology class $\mathrm{cl}(D)$.
3. When $X$ is compact Kähler, $H^1(X, \mathbb{Z}) \to H^1(X, \mathcal{O}_X) \cong H^{0,1}(X)$ has discrete lattice image (since $H^1(X, \mathbb{R}) \xrightarrow{\sim} H^{0,1}(X)$), so the identity component $\mathrm{Pic}^0(X) = \ker(c_1) \cong H^1(X, \mathcal{O}_X) / H^1(X, \mathbb{Z})$ is a compact complex torus of dimension $h^{0,1}(X)$.

## Depends on

- [Dolbeault complex and cohomology](../kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Poincaré–Lelong formula](../../birational-geometry/positive-currents-and-l2-methods/poincare-lelong-formula.md)

## Proof depends on

- [Dolbeault complex and cohomology](../kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Poincaré–Lelong formula](../../birational-geometry/positive-currents-and-l2-methods/poincare-lelong-formula.md)

## Sources

- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §1, pp. 139–144.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.3 and §4.4, Proposition 3.3.2 and Proposition 4.4.12.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.1.1, pp. 162–165.
