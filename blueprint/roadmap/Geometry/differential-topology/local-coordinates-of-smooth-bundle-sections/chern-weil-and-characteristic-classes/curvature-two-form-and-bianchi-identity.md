# Curvature two-form and Bianchi identity of a bundle connection

The curvature $F_\nabla \in \Omega^2(M; \operatorname{End}(E))$ of a connection $\nabla$ on a smooth vector bundle $E \to M$ is given in any local frame by Cartan's structure equation $F = dA + A \wedge A$ and satisfies the Bianchi identity $d^\nabla F_\nabla = 0$.

Let $\pi : E \to M$ be a smooth real or complex vector bundle of rank $r \ge 1$ over a smooth manifold $M$ without boundary, equipped with a linear connection $\nabla : \Omega^0(M; E) \to \Omega^1(M; E)$, extended to the exterior covariant derivative $d^\nabla : \Omega^k(M; E) \to \Omega^{k+1}(M; E)$.

**Curvature tensor and structure equation.** The operator $F_\nabla = d^\nabla \circ d^\nabla$ from $\Omega^0(M; E)$ to $\Omega^2(M; E)$ is $C^\infty(M)$-linear and defines a smooth $\operatorname{End}(E)$-valued $2$-form $F_\nabla \in \Omega^2(M; \operatorname{End}(E))$. Using the column frame convention ($\nabla e_j = \sum_i e_i A_{ij}$, $F_\nabla e_j = \sum_i e_i \Omega_{ij}$, and gauge change $e' = e g$ giving $A' = g^{-1} A g + g^{-1} dg$), the curvature matrix $\Omega \in \Omega^2(U; \mathfrak{gl}(r))$ satisfies

$$\Omega = dA + A \wedge A, \qquad \Omega' = g^{-1} \Omega g.$$

**Bianchi identity.** With respect to the induced connection on $\operatorname{End}(E)$, the curvature two-form satisfies $d^\nabla F_\nabla = 0$, equivalently $d\Omega + A \wedge \Omega - \Omega \wedge A = 0$ in every local frame.

## Depends on

- [Connection value in a local representative](../connection-value-eq-of-local-triv.md)
- [Principal G-bundle](principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](existence-of-connections-over-paracompact-bases.md)

## Proof depends on

- [Connection value in a local representative](../connection-value-eq-of-local-triv.md)
- [Principal G-bundle](principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)
- [Horizontal distribution of a connection one-form](horizontal-distribution-of-a-connection-one-form.md)
- [Existence of connections over paracompact bases](existence-of-connections-over-paracompact-bases.md)

## Sources

- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C, pp. 292–297.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. II, §5, Theorem 5.2.
