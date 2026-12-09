# Spin-c structure on an oriented Riemannian manifold

A $\mathrm{Spin}^c$ structure on an oriented Riemannian manifold $(M, g)$ is a $\mathrm{Spin}^c(n)$-equivariant principal lift of its oriented orthonormal frame bundle, determining an associated complex determinant line bundle over $M$.

Let $(M, g)$ be a smooth oriented $n$-dimensional Riemannian manifold ($n \ge 1$) with oriented orthonormal frame bundle $\pi_{\mathrm{SO}} : P_{\mathrm{SO}(n)}(M) \to M$, and let $\xi_c : \mathrm{Spin}^c(n) \to \mathrm{SO}(n)$ and $\det_c : \mathrm{Spin}^c(n) \to \mathrm{U}(1)$ be the canonical covering and determinant homomorphisms.

1. **$\mathrm{Spin}^c$ structure:** A **$\mathrm{Spin}^c$ structure** on $(M, g)$ is a pair $(P_{\mathrm{Spin}^c(n)}(M), \Lambda_c)$ consisting of a principal $\mathrm{Spin}^c(n)$-bundle $\pi_{\mathrm{Spin}^c} : P_{\mathrm{Spin}^c(n)}(M) \to M$ and a smooth bundle map $\Lambda_c : P_{\mathrm{Spin}^c(n)}(M) \to P_{\mathrm{SO}(n)}(M)$ covering $\mathrm{id}_M$ that is equivariant with respect to $\xi_c$:

$$
\Lambda_c(p \cdot h) = \Lambda_c(p) \cdot \xi_c(h) \qquad \text{for all } p \in P_{\mathrm{Spin}^c(n)}(M),\; h \in \mathrm{Spin}^c(n).
$$

2. **Determinant line bundle:** Every $\mathrm{Spin}^c$ structure determines an associated Hermitian complex line bundle $L = P_{\mathrm{Spin}^c(n)}(M) \times_{\det_c} \mathbb{C} \to M$ (equivalently, $\Lambda_c$ corresponds to a $\mathrm{Spin}^c(n)$-equivariant double cover of the fiber product $P_{\mathrm{SO}(n)}(M) \times_M P_{\mathrm{U}(1)}(L)$ via $(\xi_c, \det_c)$).
3. **Isomorphism:** Two $\mathrm{Spin}^c$ structures $(P_1, \Lambda_{c,1})$ and $(P_2, \Lambda_{c,2})$ are **isomorphic** if there is a $\mathrm{Spin}^c(n)$-equivariant principal bundle isomorphism $F : P_1 \xrightarrow{\sim} P_2$ over $M$ satisfying $\Lambda_{c,2} \circ F = \Lambda_{c,1}$.

## Depends on

- [Exact sequences and unitary lift for Spin^c(n)](../pin-spin-and-spin-c-groups/spinc-group-and-exact-sequences.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Proof depends on

- [Exact sequences and unitary lift for Spin^c(n)](../pin-spin-and-spin-c-groups/spinc-group-and-exact-sequences.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Appendix D (pp. 390–401).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 2.
