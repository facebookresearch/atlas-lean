# Spin structure on an oriented Riemannian manifold

A spin structure on an oriented Riemannian manifold $(M, g)$ is a $\mathrm{Spin}(n)$-equivariant double cover of its oriented orthonormal frame bundle, with two spin structures equivalent if they are isomorphic over the frame bundle.

Let $(M, g)$ be a smooth oriented $n$-dimensional Riemannian manifold ($n \ge 1$), and let $\pi_{\mathrm{SO}} : P_{\mathrm{SO}(n)}(M) \to M$ be its principal $\mathrm{SO}(n)$-bundle of positively oriented orthonormal tangent frames. Denote by $\xi = \widetilde{\operatorname{Ad}} : \mathrm{Spin}(n) \to \mathrm{SO}(n)$ the canonical double-cover homomorphism with kernel $\{\pm 1\}$.

1. **Spin structure:** A **spin structure** on $(M, g)$ is a pair $(P_{\mathrm{Spin}(n)}(M), \Lambda)$ consisting of a principal $\mathrm{Spin}(n)$-bundle $\pi_{\mathrm{Spin}} : P_{\mathrm{Spin}(n)}(M) \to M$ and a smooth $2$-fold covering map $\Lambda : P_{\mathrm{Spin}(n)}(M) \to P_{\mathrm{SO}(n)}(M)$ covering $\mathrm{id}_M$ ($\pi_{\mathrm{SO}} \circ \Lambda = \pi_{\mathrm{Spin}}$) that is equivariant with respect to $\xi$:

$$
\Lambda(p \cdot h) = \Lambda(p) \cdot \xi(h) \qquad \text{for all } p \in P_{\mathrm{Spin}(n)}(M),\; h \in \mathrm{Spin}(n).
$$

2. **Isomorphism of spin structures:** Two spin structures $(P_1, \Lambda_1)$ and $(P_2, \Lambda_2)$ on $(M, g)$ are **isomorphic** if there exists a $\mathrm{Spin}(n)$-equivariant principal bundle isomorphism $F : P_1 \xrightarrow{\sim} P_2$ over $M$ such that $\Lambda_2 \circ F = \Lambda_1$.
3. **Spin manifold:** A smooth manifold $M$ is a **spin manifold** if it is orientable and admits a spin structure for a chosen Riemannian metric and orientation.

## Depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](../pin-spin-and-spin-c-groups/pin-and-spin-double-cover-exact-sequences.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Proof depends on

- [Exact double-cover sequences for Pin, Spin, and reduced Spin groups](../pin-spin-and-spin-c-groups/pin-and-spin-double-cover-exact-sequences.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
