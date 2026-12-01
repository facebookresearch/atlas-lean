# Domination of the Euler factors at split primes by $|\mu| \star \chi_D$

Let $D$ be a [fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/is-fundamental-discriminant.md), let $\chi_D(n) = \left(\frac{D}{n}\right)$ be the Kronecker symbol and let
$\nu_D = |\mu| \star \chi_D$, as in [the values and Euler product of $|\mu| \star \chi_D$](dedekind-zeta-over-zeta-coefficients.md).
Let $S$ be a finite set of primes $p$ with $\chi_D(p) = 1$, and write

$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} = \sum_{n \ge 1} g_S(n) n^{-s} \qquad (\operatorname{Re} s > 1),$$

so that $g_S(n) = 2^{\omega(n)}$ when every prime factor of $n \ge 1$ lies in $S$ and $g_S(n) = 0$ otherwise. Then
$|g_S(n)| \le \nu_D(n)$ for every $n \ge 1$: in Oesterlé's notation $A \ll B$ for $|a_n| \le b_n$ (§3, p. 314),

$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} \ll \sum_{n \ge 1} \nu_D(n) n^{-s}.$$

Remark. For $D \ne 1$ and $K = \mathbb{Q}(\sqrt D)$ the right side is $\zeta_K(s)/\zeta(2s)$, by
[the Euler product of $\zeta_K(s)/\zeta(2s)$](dedekind-zeta-over-zeta-double-euler-product.md); this is the domination
Oesterlé uses for two split primes in the proof of Lemme 1 of §3.5 ("(cf. 1.4)", p. 318).

The argument (recomputed). For $p \in S$, $(1 + p^{-s})/(1 - p^{-s}) = 1 + 2 \sum_{k \ge 1} p^{-ks}$, and
$\nu_D(p^k) = 2$ for $k \ge 1$, as $\chi_D(p) = 1$. So on the $n$ whose prime factors lie in $S$,
$g_S(n) = 2^{\omega(n)} = \nu_D(n)$ by multiplicativity, and elsewhere $g_S(n) = 0 \le \nu_D(n)$.

## Depends on

- [Values and Euler product of $|\mu| \star \chi_D$](dedekind-zeta-over-zeta-coefficients.md), for $\nu_D$

## Proof depends on

- [Values and Euler product of $|\mu| \star \chi_D$](dedekind-zeta-over-zeta-coefficients.md), for $\nu_D(p^k)$, multiplicativity and $\nu_D \ge 0$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, the notation $A \ll B$ (§3, p. 314) and, for two split primes, the domination in the proof of Lemme 1 of §3.5 (p. 318), "(cf. 1.4)", [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
