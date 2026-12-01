# The squared series dominates $\Psi(s + \frac12) G(U^*, s + \frac12)$, coefficientwise

Let $U$ be real, let $\psi_n, g_n$ be complex numbers and $z_n, b_n, b^0_n$ real numbers such that, for every $n \ge 1$,
$0 \le b^0_n \le b_n$, $|\psi_n| \le z_n$ and $|g_n| \le (b \star b)_n = \sum_{kl = n} b_k b_l$. Let $g^*_n = 0$ if $n$ is $\lceil U\rceil$-smooth (every
prime factor of $n$ is $< U$) and $g^*_n = g_n$ otherwise, and let $e_n = (b \star b)_n - (b^0 \star b^0)_n$ for $n < U$ and $e_n = (b \star b)_n$
for $n \ge U$. Then for every $n$,

$$\Bigl|\sum_{kl = n} \psi_k\, g^*_l\Bigr| \le \sum_{kl = n} z_k\, e_l.$$

In Oesterlé's application, $\psi_n$ and $g_n$ are the coefficients of $\Psi(s + 1/2)$ and $G(s + 1/2)$. Since $G = \prod_p G_p$ is an
Euler product (his condition (C2)), $G(U, s) = \prod_{p < U} G_p(s)$ has the coefficients of $G$ on the $\lceil U\rceil$-smooth numbers and
$0$ elsewhere, so by his (3.1.2)–(3.1.3) the $g^*_n$ are the coefficients of $G(U^*, s + 1/2) = G(s + 1/2) - G(U, s + 1/2)$. Let $-d$
be a fundamental discriminant with $d > 4$, $K = \mathbb{Q}(\sqrt{-d})$, let $q$ run over the reduced positive definite forms of
discriminant $-d$, and let $a(q)$ be the first coefficient of $q$. By his condition (C1) one may take for $z_n$ the coefficients of
$\zeta(2s)^2$ and for $b_n$ those of $\zeta_K(s)/\zeta(2s) = \sum_q \bigl(a(q)^{-s} + \sum_{(m, m') \in \mathbb{Z} \times \mathbb{N}^*, \gcd(m, m') = 1} q(m, m')^{-s}\bigr)$
(his (1.3.2)), with $b^0_n$ those of $\sum_q a(q)^{-s}$. Then $\sum_{kl = n} z_k e_l$ are the coefficients of his series $\varphi$: the
square of $\sum_q \bigl(a(q)^{-s} \zeta(2s) + \sum_{(m, m') \in \mathbb{Z} \times \mathbb{N}^*} q(m, m')^{-s}\bigr) = \zeta_K(s)$ (his (1.3.1)) less the terms
$a(q)^{-s} a(q')^{-s} \zeta(2s)^2$ with $a(q) a(q') < U$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (pp. 316–317), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
