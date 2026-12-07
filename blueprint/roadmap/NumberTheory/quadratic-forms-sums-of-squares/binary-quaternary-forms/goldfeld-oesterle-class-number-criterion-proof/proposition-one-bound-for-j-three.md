# Oesterlé's Proposition 1 c): the bound for $J_3$

With $d$, $h$, $Q_d^{\mathrm{réd}}$, $a(q)$, $M$, $\gamma$, $U$ and the integrals $J_1$, $J_2$, $J_3$ of
[Oesterlé's (3.4.3)](j-u-star-three-integrals.md), and $\sigma > 1$:

$$J_3 \le c_6 \frac{h^2}{\sqrt d}, \qquad c_6 = 4\pi^2 e M^{3/2} \sup(2, \log(4M)).$$

The argument. In the same way, writing $2^{2s} \gamma(s + \frac12) = M^{1/2} \iint e^{-u_1 - u_2} (u_1 u_2)^{-1/2} (4 M u_1 u_2)^s \, du$,
$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} M^{1/2} \iint e^{-u_1 - u_2} (u_1 u_2)^{-1/2} \bigl[\int x^s (\frac{s}{s - 1})^2 (s - \frac12)^{-3} \frac{ds}{2\pi i}\bigr]_{x = 4 M u_1 u_2} du$,
and [(3.4.9)](residue-bound-three-four-nine.md) gives, for every $\varepsilon > 0$,
$J_3 \le \frac{\pi^2}{4} \frac{h^2}{\sqrt d} M^{1/2} \frac4\varepsilon (4M)^{1 + \varepsilon} \Gamma(\frac32 + \varepsilon)^2 = \frac{4\pi^2}{\varepsilon} (4M)^\varepsilon \Gamma(\frac32 + \varepsilon)^2 M^{3/2} \frac{h^2}{\sqrt d}$.
With $\varepsilon = 1/\sup(2, \log(4M)) \in (0, \frac12]$, one has $\varepsilon \log(4M) \le 1$, so $(4M)^\varepsilon \le e$, and $\Gamma(\frac32 + \varepsilon)^2 \le 1$ as
$\Gamma \le 1$ on $[1, 2]$; this is c), with $c_6 = 4\pi^2 e M^{3/2} \sup(2, \log(4M))$.

## Depends on

- [Oesterlé's (3.4.3): $|J(U^*)| \le J_1 + J_2 + J_3$](j-u-star-three-integrals.md), for $J_3$

## Proof depends on

- [Oesterlé's residue bound (3.4.9)](residue-bound-three-four-nine.md)
- [Inverse Mellin transforms of the kernels of (3.4.7)–(3.4.9) times transforms of positive measures](inverse-mellin-kernel-times-transforms.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 c) and its proof (pp. 317–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
