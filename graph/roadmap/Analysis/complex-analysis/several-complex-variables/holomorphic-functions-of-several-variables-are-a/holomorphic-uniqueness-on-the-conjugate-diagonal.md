# Holomorphic uniqueness on the conjugate diagonal

**Lemma (Lebl, Lemma 3.1.4).** Let $n\ge 1$, and let $V\subset\mathbb{C}^n\times\mathbb{C}^n$ be a connected open set with coordinates $(z,\zeta)$. Write $D=\{(z,\bar z):z\in\mathbb{C}^n\}$ for the conjugate diagonal, where conjugation is coordinatewise. If $V\cap D\ne\varnothing$, then any two holomorphic functions $f,g:V\to\mathbb{C}$ that agree on $V\cap D$ agree on all of $V$.

## Proof

Put $H=f-g$. Its trace $z\mapsto H(z,\bar z)$ vanishes on the open set of $z$ for which $(z,\bar z)\in V$. On that set, for each $k=1,\ldots,n$, the chain rule gives

$$
\frac{\partial}{\partial z_k}[H(z,\bar z)] = (\partial_{z_k}H)(z,\bar z),
\qquad
\frac{\partial}{\partial \bar z_k}[H(z,\bar z)] = (\partial_{\zeta_k}H)(z,\bar z).
$$

The derivatives on the left are Wirtinger derivatives of the trace. Since the trace is zero, both holomorphic partial derivatives on the right also vanish on $V\cap D$. Each of those derivatives is holomorphic, so repeating the argument shows that every mixed holomorphic partial derivative of $H$ vanishes on $V\cap D$. The Taylor series at any point of $V\cap D$ is therefore zero, so $H$ vanishes on a complex neighborhood of that point.

To spell out the identity-theorem step, let $A$ be the set of points of $V$ at which $H$ vanishes on a neighborhood in $V$. The set $A$ is open by definition and nonempty because it contains $V\cap D$. The function $H$ and all its mixed holomorphic partial derivatives vanish on $A$. They are continuous, so they also vanish at every point in the closure of $A$ relative to $V$. At each such point the convergent Taylor series of $H$ is zero, so the point belongs to $A$. Thus $A$ is also closed in $V$, and connectedness gives $A=V$.

## Application to complexification

Take $n=1$ and consider Lebl’s example $z\mapsto 1/(1+|z|^2)$ from Remark 3.1.6. If an entire function $F:\mathbb{C}^2\to\mathbb{C}$ had this trace on the conjugate diagonal, then the holomorphic function $(z,\zeta)\mapsto (1+z\zeta)F(z,\zeta)$ would equal $1$ there, since $z\bar z=|z|^2$. Applying the lemma on $V=\mathbb{C}^2$ to this product and the constant function $1$ forces them to agree everywhere. At $(z,\zeta)=(1,-1)$ the product is zero, a contradiction.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphicity is complex differentiability in the independent variables $(z,\zeta)$.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](analytic-on-nhd-of-differentiable-on.md): at any point where $H$ and all its holomorphic partial derivatives vanish, its convergent Taylor series gives local vanishing.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, Lemma 3.1.4 and its proof, pp. 106–107; [Remark 3.1.6, p. 108](https://www.jirka.org/scv/scv.pdf#page=108) for the example and its polar set.
