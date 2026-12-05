# Oesterlé's Proposition 1 b): the bound for $J_2$

With $d$, $h$, $Q_d^{\mathrm{réd}}$, $a(q)$, $M$, $\gamma$, $U$ and the integrals $J_1$, $J_2$, $J_3$ of
[Oesterlé's (3.4.3)](j-u-star-three-integrals.md), and $\sigma > 1$:

$$J_2 \le c_5 h \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1}, \qquad c_5 = 16\pi \Gamma(\tfrac32)^2 \zeta(2) M^{3/2} = \frac{2\pi^4}{3} M^{3/2}.$$

The argument. In the same way, expanding $\sum_q a(q)^{-s} \zeta(2s) = \sum_{q, k} (a(q) k^2)^{-s}$,
$J_2 = \pi h d^{-1/2} M^{1/2} \sum_{q, k} \iint e^{-u_1 - u_2} (u_1 u_2)^{-1/2} \bigl[\int x^s \frac{s}{s - 1} (s - \frac12)^{-3} \frac{ds}{2\pi i}\bigr]_{x = 2 d^{1/2} M u_1 u_2/(a(q) k^2)} du$,
and [(3.4.8)](residue-bound-three-four-eight.md) gives $J_2 \le 16\pi h M^{3/2} \Gamma(\frac32)^2 \zeta(2) \sum_q a(q)^{-1}$, which is b), as $\Gamma(\frac32)^2 = \pi/4$.

## Depends on

- [Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$](j-u-star-three-integrals.md), for $J_2$

## Proof depends on

- [Oesterlé's residue bound (3.4.8)](residue-bound-three-four-eight.md)
- [Inverse Mellin transforms of the kernels of (3.4.7)–(3.4.9) times transforms of positive measures](inverse-mellin-kernel-times-transforms.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 b) and its proof (pp. 317–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
