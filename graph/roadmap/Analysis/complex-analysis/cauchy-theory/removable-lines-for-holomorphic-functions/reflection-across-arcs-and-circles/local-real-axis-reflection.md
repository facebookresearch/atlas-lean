# Conjugate reflection on a symmetric plane domain

Let $U\subseteq\mathbb C$ be a domain stable under $z\mapsto\bar z$. Let $f$ be continuous on $U\cap\{\operatorname{Im}z\ge0\}$, holomorphic on its upper open half, and real on $U\cap\mathbb R$. Keeping $f$ on the closed upper side and putting $F(z)=\overline{f(\bar z)}$ on the lower side defines a holomorphic function on $U$.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real axis](../real-axis.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md): the holomorphic upper function has vanishing barred derivative.
- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md): away from the axis the double conjugation preserves the Cauchy–Riemann condition.
- [The barred Wirtinger derivative of the conjugate reflection](barred-wirtinger-derivative-of-conjugate-reflection.md)
- [Vanishing boundary integrals for triangles meeting the real axis](vanishing-boundary-integrals-for-triangles-meeting-the-real-axis.md)

## Expansion


Apply Cauchy’s theorem for triangles on each open side to obtain the zero boundary integrals used in the triangle lemma. After the lemma gives vanishing for triangles meeting the axis, apply Morera’s theorem to the continuous reflected function (Lebl, §10.1, proof of Theorem 10.1.1, p. 221).

## Related topics

- [Schwarz reflection principle](../../schwarz-reflection.md): the base result takes the whole upper half-plane as the initial side.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.1, Theorem 10.1.1 and Figure 10.1, pp. 220–221. The lower-side Wirtinger calculation uses the conjugation identities and chain rule posed in Exercises 2.2.8 and 2.2.10, p. 34; the Morera argument across the axis is given on p. 221.
