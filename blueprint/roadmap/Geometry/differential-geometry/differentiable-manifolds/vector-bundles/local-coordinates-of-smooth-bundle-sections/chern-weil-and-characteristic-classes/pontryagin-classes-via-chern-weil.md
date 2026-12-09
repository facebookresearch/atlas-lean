# Pontryagin classes via Chern–Weil theory

For a smooth real vector bundle $E \to M$ of rank $r$ with metric connection $\nabla$, the degree-$4k$ components of $\det(I - \frac{1}{2\pi} F_\nabla)$ define the real Pontryagin classes $p_k(E) \in H^{4k}_{\mathrm{dR}}(M)$ satisfying $p_k(E) = (-1)^k c_{2k}(E \otimes \mathbb{C})$, while odd Chern classes of the complexification vanish in real cohomology.

Let $E \to M$ be a smooth real vector bundle of rank $r \ge 1$ over a smooth manifold $M$ without boundary, equipped with a Euclidean bundle metric and a metric-compatible connection $\nabla$ (so in any local orthonormal frame the curvature matrix $\Omega \in \Omega^2(U; \mathfrak{so}(r))$ is skew-symmetric).

**Vanishing of odd degrees.** Because $\Omega^T = -\Omega$, every odd-degree coefficient of $\det(I - \frac{1}{2\pi}\Omega)$ vanishes identically, so $c_{2j+1}(E \otimes_{\mathbb{R}} \mathbb{C}) = 0$ in $H^{4j+2}_{\mathrm{dR}}(M)$.

**Pontryagin classes.** The $k$-th **real Pontryagin class** $p_k(E) \in H^{4k}_{\mathrm{dR}}(M)$ ($0 \le k \le \lfloor r/2 \rfloor$) is represented by the degree-$4k$ homogeneous component of

$$\det\!\left(I - \frac{1}{2\pi} F_\nabla\right) = 1 + p_1(\nabla) + p_2(\nabla) + \cdots + p_{\lfloor r/2 \rfloor}(\nabla),$$

and satisfies $p_k(E) = (-1)^k c_{2k}(E \otimes_{\mathbb{R}} \mathbb{C})$.

**Naturality and Whitney sum in real cohomology.** $p(f^* E) = f^* p(E)$ and $p(E \oplus F) = p(E) \smile p(F)$ in $H^{4*}_{\mathrm{dR}}(M)$.

## Depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [Chern classes via Chern–Weil theory](chern-classes-via-chern-weil.md)

## Proof depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [Chern classes via Chern–Weil theory](chern-classes-via-chern-weil.md)

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Ch. 15 and Appendix C, pp. 312–313.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969, Ch. XII, §4.
