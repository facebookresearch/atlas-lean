# Square roots of a fundamental discriminant modulo $4n$

Let $D < -4$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), that is, $D = -d$ with $-d$ the discriminant of an imaginary quadratic field and $d > 4$; let $\chi_D(m) = \left(\frac{D}{m}\right)$ be the [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), and let
$\nu_D = |\mu| \star \chi_D$, so that $\nu_D$ is multiplicative with $\nu_D(p^k) = \chi_D(p)^{k - 1}(1 + \chi_D(p))$
([values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md)). Then for every $n \ge 1$

$$\#\{\beta \in \mathbb{Z}/2n\mathbb{Z} : \beta^2 \equiv D \pmod{4n}\} = \nu_D(n).$$

The argument. Write $N(n)$ for the left side. Since $\beta^2 \equiv D \pmod 4$ fixes $\beta$ modulo $2$ (as $\beta \equiv D$),
$N(n)$ is the number of $\beta$ modulo $2n$ with $\beta \equiv D \pmod 2$ and $\beta^2 \equiv D \pmod{4n}$, and the Chinese remainder theorem makes $N$
multiplicative. For an odd prime $p \nmid D$, the congruence $\beta^2 \equiv D \pmod{p^k}$ has $1 + \chi_D(p)$ solutions modulo $p^k$ (Hensel's lemma
lifts each root modulo $p$ uniquely). For an odd prime $p \mid D$, $p^2 \nmid D$ as $D$ is fundamental, so there is one solution modulo $p$ and
none modulo $p^k$ for $k \ge 2$, matching $\nu_D(p) = 1$ and $\nu_D(p^k) = 0$. For $p = 2$: if $D \equiv 1 \pmod 4$, the solutions of
$\beta^2 \equiv D \pmod{2^{k + 2}}$ with $\beta$ odd, counted modulo $2^{k + 1}$, are $2$ or $0$ as $D \equiv 1$ or $5 \pmod 8$, that is
$1 + \chi_D(2)$ (and $\chi_D(2)^{k - 1}(1 + \chi_D(2))$ is then $2$ or $0$); if $4 \mid D$, then $D/4 \equiv 2, 3 \pmod 4$ and
$\beta = 2\beta'$ with $\beta'^2 \equiv D/4 \pmod{2^k}$, which has one solution modulo $2^k$ for $k = 1$ and none for $k \ge 2$, matching $\chi_D(2) = 0$.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi_D$
- [Values and Euler product of $|\mu| \star \chi_D$](../../../../zeta-l-functions/dedekind-zeta-functions/abs-moebius-mul-kronecker-sym-values-has.md), for $\nu_D$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.1, the imaginary quadratic field of discriminant $-d$ (p. 311); (1.3.1) for $d > 4$, (1.3.2) and §1.4 b) (p. 312), for $\nu_n$, the coefficients of $\zeta_K(s)/\zeta(2s)$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
