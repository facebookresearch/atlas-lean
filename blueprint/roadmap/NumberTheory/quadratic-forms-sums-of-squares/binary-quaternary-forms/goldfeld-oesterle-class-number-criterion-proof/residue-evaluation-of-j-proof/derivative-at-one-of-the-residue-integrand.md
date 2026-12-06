# The derivative at $1$ of the residue numerator

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), and let $M$, $\gamma(s) = M^s \Gamma(s)^2$, $\Psi$ and, for real $U$, $G(U, s)$ be as in
[Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), and suppose that the holomorphic extension of $\Psi$ has a simple
zero at $s = 1$: $\Psi(s) = (s - 1)\Psi_1(s)$ with $\Psi_1$ holomorphic at $1$ and $\Psi_1(1) \ne 0$. Put
$\varphi = \gamma \Psi_1$, $c_1 = \varphi(1) = M \Psi_1(1)$, $c_2 = \varphi'(1)/\varphi(1)$ and
$\psi_U(s) = d^{s - 1} \varphi(s) G(U, s)$.

**Lemma.** $\psi_U$ is holomorphic at $s = 1$ and

$$\psi_U'(1) = c_1 G(U, 1)(\log d + c_2) + c_1 G'(U, 1),$$

where $G'(U, s)$ is the derivative in $s$.

## Proof

The derivative of $d^{s - 1}$ is $\log d \cdot d^{s - 1}$, which is $\log d$ at $s = 1$, and $\varphi(1) = c_1$,
$\varphi'(1) = c_1 c_2$; the product rule gives the formula. $G(U, \cdot)$ is holomorphic at $1$ by
[Oesterlé's partial Euler products on $\operatorname{Re} s > 1/2$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/partial-euler-holomorphic.md), and $\varphi = \gamma \Psi_1$ is holomorphic at $1$, $\Gamma$ being
analytic there.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for $d$
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $\gamma$, $\Psi$ and $G(U, s)$

## Proof depends on

- [Oesterlé's partial Euler products on $\operatorname{Re} s > 1/2$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/partial-euler-holomorphic.md)
- [Analyticity of the Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) (p. 314), and §3.2 (p. 315),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): $c_1$, $c_2$ and the residue in (3.2.1).
