# Clifford bundle and Clifford module (Dirac) bundle of a Riemannian manifold

The Clifford bundle of a Riemannian manifold attaches to each point the Clifford algebra of the tangent space with respect to the negative-definite metric $-g_x$, and a Dirac bundle equips a smooth vector bundle with a Clifford action, compatible metric, and compatible connection.

Let $(M, g)$ be a smooth $n$-dimensional Riemannian manifold ($n \ge 1$). Throughout Riemannian spin geometry, the fiberwise Clifford convention is $v \cdot w + w \cdot v = -2 g_x(v, w)$ (matching $C\ell(T_x M, -g_x) \cong C\ell(0, n)$ under the algebraic $v^2 = Q(v)$ convention).

1. **Clifford bundle:** The **Clifford bundle** $C\ell(TM, g) \to M$ is the smooth bundle of associative $\mathbb{Z}/2$-graded real algebras whose fiber at $x \in M$ is $C\ell(T_x M, -g_x)$, equivalently the associated bundle $P_{\mathrm{O}(n)}(TM) \times_{\mathrm{O}(n)} C\ell(0, n)$ formed from the orthonormal frame bundle $P_{\mathrm{O}(n)}(TM)$ via the canonical $\mathrm{O}(n)$-action by Clifford automorphisms. Its complexification is $\mathbb{C}\ell(TM) = C\ell(TM, g) \otimes_{\mathbb{R}} \mathbb{C}$.
2. **Induced Levi-Civita connection on $C\ell(TM, g)$:** The Levi-Civita connection $\nabla$ on $TM$ extends uniquely to a derivation connection on $C\ell(TM, g)$ preserving the algebra multiplication, $\mathbb{Z}/2$-grading, and bundle metric.
3. **Dirac bundle (Clifford module bundle):** A **Dirac bundle** over $(M, g)$ is a smooth (real or complex) vector bundle $S \to M$ equipped with:
   - a smooth left $C\ell(TM, g)$-module action $c : TM \otimes S \to S$ written $(X, \psi) \mapsto X \cdot \psi$ (satisfying $X \cdot (Y \cdot \psi) + Y \cdot (X \cdot \psi) = -2 g(X, Y)\,\psi$);
   - a Riemannian or Hermitian fiber metric $\langle \cdot, \cdot \rangle_S$ for which Clifford multiplication by every real tangent vector is skew-adjoint ($\langle X \cdot \psi, \phi \rangle_S = -\langle \psi, X \cdot \phi \rangle_S$);
   - a metric-compatible connection $\nabla^S$ satisfying the **Clifford Leibniz rule** $\nabla^S_X(\alpha \cdot \psi) = (\nabla_X \alpha) \cdot \psi + \alpha \cdot (\nabla^S_X \psi)$ for all smooth sections $\alpha$ of $C\ell(TM, g)$ and $\psi$ of $S$.

## Depends on

- [Even Odd eq parity Piece](../../../multilinear-algebra/graded-tensor-algebras/even-odd-eq-parity-piece.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Proof depends on

- [Even Odd eq parity Piece](../../../multilinear-algebra/graded-tensor-algebras/even-odd-eq-parity-piece.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](../../../../Geometry/differential-topology/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/existence-of-connections-over-paracompact-bases.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Grundlehren der mathematischen Wissenschaften 298, Springer, 1992, Ch. 3, §3.3 (pp. 110–117).
