# Oesterlé's Proposition 1 a): the bound for $J_1$

With $d$, $h$, $Q_d^{\mathrm{réd}}$, $a(q)$, $M$, $\gamma$, $U$ and the integrals $J_1$, $J_2$, $J_3$ of
[Oesterlé's (3.4.3)](j-u-star-three-integrals.md), and $\sigma > 1$, there is a constant $c_4$ depending only on $M$ such that

$$J_1 \le c_4 \frac{h^2}{\sqrt U} \Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4.$$

Oesterlé's Proposition 1 a) (p. 317) gives the value $c_4 = M/96$, but the coefficient bound printed in its proof fails at $\ell = 0$: p. 317 bounds the coefficient of degree $\ell$ of the polynomial $P$ below ($0 \le \ell \le 3$) by $C_4^\ell 3^{4 - \ell}$, which is $81$ at $\ell = 0$, while that coefficient is $\approx 107.74$. The argument below proves $c_4 = M/72$.

The argument. Writing $\Gamma(s + \frac12)^2$ as the double integral $\iint e^{-u_1 - u_2} (u_1 u_2)^{s - 1/2} du_1 du_2$ and using Fubini,
$J_1 = h^2 d^{-1/2} M^{1/2} \iint e^{-u_1 - u_2} (u_1 u_2)^{-1/2} \bigl[\int x^s s^2 (s - \frac12)^{-5} \frac{ds}{2\pi i}\bigr]_{x = dM u_1 u_2/U} du$,
and [(3.4.7)](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/mellin-inv-sq-mul-inv-sub-half-pow-five.md), integrated back, gives $J_1 \le \frac{h^2 M}{\sqrt U} V$, $V$ the value at $s = \frac12$ of
$\frac{1}{4!} \frac{d^4}{ds^4}(\Gamma(s + \frac12)^2 (\frac{dM}{U})^{s - 1/2} s^2) + \frac{1}{3!} \frac{d^2}{ds^2}(\Gamma(s + \frac12)^2 (\frac{dM}{U})^{s - 1/2})$. With $u = s - \frac12$,
$y = \log \frac{dM}{U}$ and $\Gamma(1 + u)^2 = \sum_k f_k u^k$ ($f_0 = 1$, $f_1 = -2\gamma_E$, $f_2 = 2\gamma_E^2 + \zeta(2)$, from
$\log \Gamma(1 + u) = -\gamma_E u + \sum_{k \ge 2} (-1)^k \zeta(k) u^k/k$), $V = [u^4]\bigl(\Gamma(1+u)^2 e^{yu} (u + \frac12)^2\bigr) + \frac13 [u^2]\bigl(\Gamma(1+u)^2 e^{yu}\bigr)
= \frac{1}{96} P(y)$ with $P$ monic of degree 4: expanding,
$P(y) = y^4 + (4 f_1 + 16) y^3 + (12 f_2 + 48 f_1 + 64) y^2 + (24 f_3 + 96 f_2 + 128 f_1) y + (24 f_4 + 96 f_3 + 128 f_2)$, where, with
$a_1 = -2\gamma_E$, $a_2 = \zeta(2)$, $a_3 = -\frac23 \zeta(3)$, $a_4 = \frac12 \zeta(4)$ the coefficients of $2 \log \Gamma(1 + u)$, $f_1 = a_1$,
$f_2 = a_2 + \frac{a_1^2}{2}$, $f_3 = a_3 + a_1 a_2 + \frac{a_1^3}{6}$, $f_4 = a_4 + a_1 a_3 + \frac{a_2^2}{2} + \frac{a_1^2 a_2}{2} + \frac{a_1^4}{24}$. Numerically
$f_1 \approx -1.15443$, $f_2 \approx 2.31129$, $f_3 \approx -2.95676$, $f_4 \approx 3.98931$, and the coefficients of $P$ of degrees
$0, 1, 2, 3$ are $\approx 107.74$, $3.15$, $36.32$, $11.38$: all nonnegative,
and at most $\frac43 C_4^\ell 3^{4 - \ell}$ ($= 108, 144, 72, 16$). Hence $P(y) \le P(|y|) \le \frac43 (|y| + 3)^4$ and
$J_1 \le \frac{M}{72} \frac{h^2}{\sqrt U} (|y| + 3)^4$, so that $c_4 = M/72$ works.

## Depends on

- [Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$](j-u-star-three-integrals.md), for $J_1$

## Proof depends on

- [Oesterlé's residue bound (3.4.7)](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/mellin-inv-sq-mul-inv-sub-half-pow-five.md)
- [Inverse Mellin transforms of the kernels of (3.4.7)–(3.4.9) times transforms of positive measures](inverse-mellin-kernel-times-transforms.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 a) and its proof (pp. 317–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
