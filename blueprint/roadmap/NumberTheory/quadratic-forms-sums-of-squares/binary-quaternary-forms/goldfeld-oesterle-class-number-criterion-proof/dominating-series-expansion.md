# Expanding the dominating series of J(U*)

Let $R$ be a finite set of forms $q = (a, b, c)$ with $a > 0$ and $b^2 - 4ac < 0$, write $q(m, n) = a m^2 + b m n + c n^2$, and let $b_n$ and $b^0_n$
be the coefficients of

$$B(s) = \sum_{q \in R} \Bigl(a(q)^{-s} + \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1},\ \gcd(m, n) = 1} q(m, n)^{-s}\Bigr) \quad\text{and}\quad \sum_{q \in R} a(q)^{-s},$$

and $z_n$ those of $\zeta(2s)^2$. For real $U$ let $e_n = \sum_{kl = n} b_k b_l - \sum_{kl = n} b^0_k b^0_l$ for $n < U$ and $e_n = \sum_{kl = n} b_k b_l$ for
$n \ge U$, and let $\varphi_n = \sum_{kl = n} z_k e_l$. Then for $\operatorname{Re} s > 1$ the series $\sum z_n n^{-s}$, $\sum_n (\sum_{kl = n} b_k b_l) n^{-s}$ and $\sum \varphi_n n^{-s}$ converge absolutely, and

$$\sum_{n \ge 1} \varphi_n n^{-s} = \sum_{q, q' \in R} \Bigl([a a' \ge U]\, a^{-s} a'^{-s} \zeta(2s)^2 + a^{-s} \zeta(2s) L_{q'}(s) + a'^{-s} \zeta(2s) L_q(s) + L_q(s) L_{q'}(s)\Bigr),$$

where $a = a(q)$, $a' = a(q')$ and $L_q(s) = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s}$. When $R$ is the set of reduced forms of
discriminant $-d$, $\varphi$ is the series of [the domination by the squared series](../../../zeta-l-functions/dedekind-zeta-functions/norm-convolution-tail-le-convolution-squ.md).

The argument (recomputed). The series of a Dirichlet convolution is the product of the series, so $\sum \varphi_n n^{-s} = \zeta(2s)^2 \bigl(B(s)^2 - \sum_{a a' < U} a^{-s} a'^{-s}\bigr)$,
as $b^0 \star b^0$ counts the pairs $(q, q')$ with $a a' = n$. By [the coprime representation numbers](../binary-quadratic-forms/zeta-mul-lseries-coprime-representation.md),
$\zeta(2s) B(s) = \sum_q (a^{-s} \zeta(2s) + L_q(s))$; squaring and removing the terms $a^{-s} a'^{-s} \zeta(2s)^2$ with $a a' < U$ gives the expansion.

## Proof depends on

- [The coprime representation numbers of a positive definite form](../binary-quadratic-forms/zeta-mul-lseries-coprime-representation.md)

## Sources

- Recomputed; Oesterlé expands $\varphi$ in Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4 (p. 317), using his (1.3.1)–(1.3.2) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
