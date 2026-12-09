# Euler class via the Pfaffian in Chern–Weil theory

For an oriented smooth real vector bundle $E \to M$ of even rank $2m$ with a metric connection $\nabla$, applying the $\mathrm{SO}(2m)$-invariant Pfaffian polynomial to $\frac{1}{2\pi} F_\nabla$ defines the real Euler class $e(E) \in H^{2m}_{\mathrm{dR}}(M)$, which reverses sign under orientation reversal and satisfies $e(E)^2 = p_m(E)$.

Let $E \to M$ be an oriented smooth real vector bundle of even rank $2m \ge 2$ over a smooth manifold $M$ without boundary, equipped with a Euclidean bundle metric and metric-compatible connection $\nabla$. On $\mathfrak{so}(2m)$, the **Pfaffian** $\operatorname{Pf} \in I^m(\mathrm{SO}(2m))$ is the unique $\mathrm{SO}(2m)$-invariant homogeneous polynomial of degree $m$ satisfying $\operatorname{Pf}(A)^2 = \det(A)$ and $\operatorname{Pf}(\operatorname{diag}(J, \dots, J)) = 1$ for $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$.

Then:

**Euler form and class.** The $2m$-form $e(\nabla) = \operatorname{Pf}(F_\nabla / (2\pi)) \in \Omega^{2m}(M)$ is globally defined, closed, and represents a cohomology class $e(E) = [e(\nabla)] \in H^{2m}_{\mathrm{dR}}(M)$ independent of the metric and metric connection.

**Properties.** Reversing the orientation of $E$ negates $e(E)$; $e(E \oplus F) = e(E) \smile e(F)$ for oriented even-rank bundles; $e(E) = 0$ whenever $E$ admits a nowhere-vanishing smooth section; and in $H^{4m}_{\mathrm{dR}}(M)$,

$$e(E)^2 = p_m(E).$$

## Depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [Pontryagin classes via Chern–Weil theory](pontryagin-classes-via-chern-weil.md)

## Proof depends on

- [Chern–Weil homomorphism](chern-weil-homomorphism.md)
- [Pontryagin classes via Chern–Weil theory](pontryagin-classes-via-chern-weil.md)

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C, pp. 309–312.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969, Ch. XII, §5.
