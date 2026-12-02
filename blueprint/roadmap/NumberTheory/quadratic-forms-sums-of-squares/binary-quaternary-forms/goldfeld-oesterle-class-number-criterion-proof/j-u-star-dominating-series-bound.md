# Bounding $J(U^*)$ by a dominating Dirichlet series

Let $d$, $M$, $\gamma(s) = M^s \Gamma(s)^2$, $\Psi$, $G$ and, for $U \ge 1$, $G(U^*, s)$ and $J(U^*)$ be as in
[Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md). Then:

1. for every $\sigma > 1$ (Oesterlé's (3.4.1)),

    $$J(U^*) = \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \Psi(s + \tfrac12) G(U^*, s + \tfrac12) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i};$$

2. for every $x > 0$ and $\sigma > 1/2$, the integral

    $$K(x) = \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) x^{-s} (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i}$$

    is real and nonnegative;
3. (3.4.2) for every Dirichlet series $\varphi(s) = \sum_n \varphi_n n^{-s}$ with nonnegative coefficients, absolutely convergent for
   $\operatorname{Re} s > 1$, such that $\Psi(s + \frac12) G(U^*, s + \frac12) \ll \varphi(s)$ (each coefficient of the left side is at most,
   in absolute value, the corresponding coefficient of $\varphi$), and every $\sigma > 1$,

    $$|J(U^*)| \le \int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \varphi(s) (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i}.$$

Oesterlé, §3.4 (p. 316): "nous partirons de l'expression suivante de $J(U^*)$ (déduite de la définition par le changement de
variables $s \mapsto (s + \frac12)$)", and "D'après le lemme 2 de 3.3, [$K(x)$] est positif pour tout $x > 0$, de sorte que l'on
a (3.4.2) … pour toute série de Dirichlet $\varphi$ absolument convergente pour $\operatorname{Re}(s) > 1$ telle que
$\Psi(s + \frac12) G(U^*, s + \frac12) \ll \varphi(s)$".

The argument (recomputed). 1 is the substitution $s \mapsto s + \frac12$ in the integral defining $J(U^*)$ on the line
$\operatorname{Re} s = \sigma + \frac12 > 3/2$. For 2, $\Gamma(s + \frac12) = \int_0^\infty u^{s - 1/2} e^{-u} \, du$ is the transform
$\hat\mu(s) = \int t^{-s} \, d\mu(t)$ of the image $\mu$ of $e^{-u} u^{-1/2} \, du$ under $u \mapsto t = u^{-1}$, and
$\int t^{-\sigma} \, d\mu = \Gamma(\sigma + \frac12) < \infty$; so
$K(x) = d^{-1/2} M^{1/2} \int \hat\mu(s)^2 (x/(dM))^{-s} (s - \frac12)^{-3} \, \frac{ds}{2\pi i}$, which is
[Lemme 2](inverse-mellin-product-of-transforms.md) with $r = 2$, $\mu_1 = \mu_2 = \mu$, $a = \frac12 < \sigma$ and $m = 3$, at $x/(dM)$, hence real and
nonnegative. For 3, write $\Psi(s + \frac12) G(U^*, s + \frac12) = \sum_n c_n n^{-s}$ with $|c_n| \le \varphi_n$; on the line
$\operatorname{Re} s = \sigma > 1$ the double series and integral $\sum_n \int |c_n n^{-s}| |d^{s - 1/2} \gamma(s + \frac12) (s - \frac12)^{-3}| |ds|$
converges, since $\sum_n \varphi_n n^{-\sigma} < \infty$ and $\gamma(s + \frac12)(s - \frac12)^{-3}$ is integrable on the line. By Fubini,
$J(U^*) = \sum_n c_n K(n)$, and as $K(n) \ge 0$, $|J(U^*)| \le \sum_n \varphi_n K(n)$, which is the right side of 3 by Fubini again.

## Depends on

- [Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for the setting and $J(U^*)$

## Proof depends on

- [Inverse Mellin transforms of products of transforms of positive measures](inverse-mellin-product-of-transforms.md), for $K(x) \ge 0$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples (the measures $e^{-t} t^{-u-1} \, dt$, p. 316), and §3.4, (3.4.1)–(3.4.2) (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
