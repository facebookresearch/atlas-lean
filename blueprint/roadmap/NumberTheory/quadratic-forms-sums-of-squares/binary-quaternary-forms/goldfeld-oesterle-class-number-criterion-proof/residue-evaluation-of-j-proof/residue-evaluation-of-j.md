# Evaluation of $J(U)$ by the residue theorem

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), and let $M$, $\gamma$, $\Psi$, $G = \prod_p G_p$ and, for $U \ge 1$, $G(U, s)$ and $J(U)$ be as in
[Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), and fix $\sigma > 3/2$; in particular $\Psi$ extends
holomorphically to a neighbourhood of the half-plane $\operatorname{Re} s \ge 1$ and $\gamma \Psi$ is of rapid decay at infinity in
every vertical strip of that half-plane. Suppose moreover, completing Oesterlé's condition (C4), that $\Psi$ has a
simple zero at $s = 1$: $\Psi(s) = (s - 1)\Psi_1(s)$ on the neighbourhood below, with $\Psi_1$ holomorphic there and $\Psi_1(1) \ne 0$. Choose $0 < \eta \le 1/4$ and $\eta' > 0$ such that $\Psi$ is holomorphic on a
neighbourhood of the closed region between the line $\operatorname{Re} s = \sigma$ and the path $\Delta$, oriented upwards,
made of the half-lines $\{1 + it : t \le -\eta'\}$ and $\{1 + it : t \ge \eta'\}$ and the segments
$[1 - i\eta', 1 - \eta - i\eta']$, $[1 - \eta - i\eta', 1 - \eta + i\eta']$ and $[1 - \eta + i\eta', 1 + i\eta']$.

Let $\varphi(s) = \gamma(s) \Psi(s)/(s - 1) = \gamma(s) \Psi_1(s)$, holomorphic on the same neighbourhood, and put $c_1 = \varphi(1)$, which is
$M \Psi_1(1) \ne 0$, and $c_2 = \varphi'(1)/\varphi(1)$. On $\Delta$ and in $R_0$ below, $\Psi$ denotes this holomorphic extension; the Dirichlet series need not converge
there. Then for every real $U \ge 1$, $G(U, 1) \ne 0$ and (Oesterlé's (3.2.1))

$$J(U) = c_1 G(U, 1)\Bigl(\log d + \frac{G'(U, 1)}{G(U, 1)} + c_2\Bigr) + J_1(U), \qquad J_1(U) = \int_\Delta d^{s - 1} \gamma(s) \Psi(s) G(U, s) (s - 1)^{-3} \, \frac{ds}{2\pi i},$$

where $G'(U, s)$ is the derivative in $s$. Moreover (3.2.2), with
$c_3 = \int_\Delta |\gamma(s) \Psi(s) (s - 1)^{-3}| \, \frac{|ds|}{2\pi}$, which depends only on $\Psi$, $M$ and $\Delta$,

$$|J_1(U)| \le c_3 \sup_{s \in \Delta} |G(U, s)|.$$

The argument, by the residue theorem.
$G(U, \cdot)$ is holomorphic and bounded on $\operatorname{Re} s \ge 3/4$, and $G(U, 1) \ne 0$
([Oesterlé's partial Euler products on $\operatorname{Re} s > 1/2$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/partial-euler-holomorphic.md), with $a = 3/4$); this is where $\eta \le 1/4$ is used. The
integrand $f(s) = d^{s - 1} \gamma(s) \Psi(s) G(U, s) (s - 1)^{-3}$ of $J(U)$ is holomorphic on a neighbourhood of
the region between $\Delta$ and $\operatorname{Re} s = \sigma$ away from $s = 1$, and of rapid decay in the strip
$1 \le \operatorname{Re} s \le \sigma$, where $G(U, \cdot)$ and $d^{s - 1}$ are bounded; so the line integral defining
$J(U)$ is the integral over $\Delta$ plus $1/2\pi i$ times the boundary integral of $f$ over
$R_0 = [1 - \eta, \sigma] \times [-\eta', \eta']$
([shifting a vertical line to an indented path](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-vertical-eq-indented-path-integ.md)).
On $R_0$, $f(s) = \psi_U(s)(s - 1)^{-2}$ with $\psi_U(s) = d^{s - 1} \varphi(s) G(U, s)$ holomorphic, so this
boundary integral is $2\pi i \, \psi_U'(1)$
([the rectangle integral of $\psi(s)/(s - c)^2$](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/boundary-integral-of-bounds-mul-inv-sub.md)),
and $\psi_U'(1) = c_1 G(U, 1)(\log d + c_2) + c_1 G'(U, 1)$
([the derivative at $1$ of the residue numerator](derivative-at-one-of-the-residue-integrand.md)), which is (3.2.1). Finally
$|d^{s - 1}| \le 1$ on $\Delta$, where $\operatorname{Re} s \le 1$, which gives (3.2.2)
([the bound for $J_1(U)$](bound-for-j-one.md)).

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for $d$
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for the setting, $G(U, s)$ and $J(U)$

## Proof depends on

- [Oesterlé's partial Euler products on $\operatorname{Re} s > 1/2$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/partial-euler-holomorphic.md), for $G(U, 1) \ne 0$ and the bounds on $G(U, \cdot)$
- [Shifting a vertical line to an indented path](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/integral-vertical-eq-indented-path-integ.md), for the passage from $\operatorname{Re} s = \sigma$ to $\Delta$ and $R_0$
- [The rectangle integral of $\psi(s)/(s - c)^2$](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/boundary-integral-of-bounds-mul-inv-sub.md), for the boundary integral over $R_0$
- [The derivative at $1$ of the residue numerator](derivative-at-one-of-the-residue-integrand.md), for $\psi_U'(1)$
- [The bound for $J_1(U)$](bound-for-j-one.md), for (3.2.2)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) and condition (C4) (p. 314), and §3.2, the path $\Delta$ (figure), (3.2.1), $c_1$, $c_2$, $c_3$ and (3.2.2) (p. 315), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
