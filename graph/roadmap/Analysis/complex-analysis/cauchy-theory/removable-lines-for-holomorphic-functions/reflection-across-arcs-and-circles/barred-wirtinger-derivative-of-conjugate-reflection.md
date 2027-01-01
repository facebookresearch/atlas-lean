# The barred Wirtinger derivative of the conjugate reflection

**Lemma (from the proof of Lebl’s Theorem 10.1.1).** Let $U\subseteq\mathbb C$ be a domain invariant under complex conjugation, and let $U_+$ and $U_-$ be its intersections with the open upper and lower half-planes, respectively. If $f$ is holomorphic on $U_+$, define $G(z)=\overline{f(\bar z)}$ on $U_-$. Writing $\partial_{\bar z}=(\partial_x+i\partial_y)/2$ for $z=x+iy$, and using the same convention for the argument $w$ of $f$, one has

$$
\partial_{\bar z}G(z)=\overline{(\partial_{\bar w}f)(\bar z)}=0\qquad(z\in U_-).
$$

In particular, $G$ is holomorphic on $U_-$.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md)
- [Cauchy–Riemann criterion for complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md)

## Proof

Put $H(z)=f(\bar z)$ and write $\partial_z=(\partial_x-i\partial_y)/2$. Conjugating the values of $H$ interchanges the two Wirtinger derivatives, so $\partial_{\bar z}G=\overline{\partial_z H}$. In the chain rule for $H$, the inner argument $w=\bar z$ has $\partial_z w=0$ and $\partial_z\bar w=1$. Thus $\partial_z H(z)=(\partial_{\bar w}f)(\bar z)$. This vanishes because $\bar z\in U_+$ and $f$ is holomorphic there. The Cauchy–Riemann criterion gives the conclusion.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.1, proof of Theorem 10.1.1, pp. 220–221. The calculation on p. 221 invokes the conjugation identities and chain rule from Exercises 2.2.8 and 2.2.10.
