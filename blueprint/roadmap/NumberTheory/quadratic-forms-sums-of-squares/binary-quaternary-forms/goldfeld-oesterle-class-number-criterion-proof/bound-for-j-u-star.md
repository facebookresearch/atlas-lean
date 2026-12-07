# Oesterlé's bound for $J(U^*)$

Let $-d$ be the discriminant of an imaginary quadratic field, with $d > 4$
([fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)), let $K = \mathbb{Q}(\sqrt{-d})$,
let $Q_d^{\mathrm{réd}}$ be the finite set of [Gauss-reduced](../binary-quadratic-forms/is-gauss-reduced.md) forms $q = (a, b, c)$ with $b^2 - 4ac = -d$,
let $h = |Q_d^{\mathrm{réd}}|$ and $a(q) = a$. Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$, and let $\Psi(s) = \sum \psi_n n^{-s}$ and $G(s) = \sum g_n n^{-s}$
satisfy Oesterlé's condition (C1) in the form of [Oesterlé's (3.4.3)](j-u-star-three-integrals.md): $|\psi_n n^{-1/2}| \le z_n$ and
$|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$ for $n \ge 1$, with $z_n$ the coefficients of $\zeta(2s)^2$ and $b_n$ those of
$B(s) = \sum_{q \in Q_d^{\mathrm{réd}}} \bigl(a(q)^{-s} + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, n) = 1} q(m, n)^{-s}\bigr)$. For $U \ge 1$ let
$G(U^*, s)$ and $J(U^*)$ be as there. Then for every $U \ge 1$ and every $\sigma > 1$

$$|J(U^*)| \le c_4 \frac{h^2}{\sqrt U}\Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4 + c_5 h \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} + c_6 \frac{h^2}{\sqrt d},$$

with a constant $c_4$ depending only on $M$ (Oesterlé's Proposition 1 gives the value $M/96$), $c_5 = \frac{2\pi^4}{3} M^{3/2}$ and $c_6 = 4\pi^2 e M^{3/2} \sup(2, \log(4M))$.

By [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](zeta-over-zeta-double-reduced-forms.md),
$B(s) = \zeta_K(s)/\zeta(2s)$, so the condition above is Oesterlé's (C1),
$\Psi(s) \ll \zeta(2s - 1)^2$ and $G(s) \ll (\zeta_K(s - 1/2)/\zeta(2s - 1))^2$, where $A \ll B$ means that each coefficient of $A$ is at most, in absolute
value, the corresponding coefficient of $B$; and $h$ is the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md) $h(-d)$
by [the reduced forms of a fundamental discriminant number its class number](reduced-forms-fundamental-discriminant-card.md). These identifications are not part of the statement.

Oesterlé's $J_1$ in (3.4.4) is not the $J_1(U)$ of [the evaluation of $J(U)$](residue-evaluation-of-j-proof/residue-evaluation-of-j.md).

The argument: [Oesterlé's (3.4.3)](j-u-star-three-integrals.md) gives $|J(U^*)| \le J_1 + J_2 + J_3$, and [Proposition 1](j-u-star-proposition-one.md) bounds $J_1$, $J_2$ and $J_3$ by the three terms.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for $d$
- [Gauss-reduced binary quadratic forms](../binary-quadratic-forms/is-gauss-reduced.md), for $Q_d^{\mathrm{réd}}$
- [Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for the setting and $J(U^*)$

## Proof depends on

- [Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$](j-u-star-three-integrals.md), for (3.4.3)
- [Oesterlé's Proposition 1: bounds for $J_1$, $J_2$, $J_3$](j-u-star-proposition-one.md), for the bounds on $J_1$, $J_2$, $J_3$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, the setting ($-d$ the discriminant of an imaginary quadratic field, $d > 4$) and condition (C1) (p. 314); §3.4, (3.4.3)–(3.4.6) and Proposition 1 (pp. 316–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
