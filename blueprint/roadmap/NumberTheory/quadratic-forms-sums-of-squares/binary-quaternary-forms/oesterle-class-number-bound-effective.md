# Oesterlé's class number bound with an effectively computable constant

There is a real number $C > 0$ such that for every fundamental discriminant $D < 0$, with $d = |D|$,

$$\vartheta(d) \log d \le C\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

This is Oesterlé's Théorème 1, which asserts moreover that $C$ is effectively computable: his proof
produces $C$ from the constants of [Goldfeld's criterion](goldfeld-oesterle-class-number-criterion.md)
for finitely many explicit data. The value $C = 7000$ is
[Oesterlé's admissible constant](oesterle-class-number-lower-bound.md).

## Expansion

This node is still to be broken down. A good expansion states and links:

- the step the source leaves to the reader: for a prime $p \in P(d)$ dividing $37 \cdot 139$, the Euler
  factor $G_p$ given by the definitions of §4.2, from the values of $a_{37}(f_1)$ and $a_{139}(f_1)$ given by
  §2.1 (the level $37 \cdot 139^2$ is divisible by $37$ exactly once and by $139^2$), and the bound
  $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ in those two cases, with a source or a
  recorded computation.

The other steps are covered by the pages below.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3. Let $\chi = \left(\frac{D}{\cdot}\right)$, so $\chi(-1) = -1$.

- [A split prime to the power of the class number is at least $|D|/4$](../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md), with $p = 37$: if $\chi(37) = 1$, that is $\chi(-37) = -1$, then $\log(d/4) \ge h(D) \log 37$, so $\vartheta(d) \log d \le \log d \le (\log 37 + \log 4)\, h(D)$; for $d \in \{3, 4\}$, $\vartheta(d) = 1$, $h(D) = 1$ and $\log d \le \log 4$
- [Class numbers of the discriminants $-3$, $-4$ and $-12$](kronecker-s-class-number-sums/gauss-class-number-small.md), for $h(-3) = h(-4) = 1$
- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for the newform $f_1 = f_0 \otimes \chi_0$ of level $37 \cdot 139^2$ with $\operatorname{ord}_{s=1} L(f_1, s) = 3$, $\varepsilon(f_0) = 1$ and $\varepsilon(f_1) = -1$
- [Twists of weight-two newforms by quadratic characters](../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md), for $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_0 \otimes \chi_0\chi)$, equal to $\chi_0\chi(-37) = -\chi(-37)$ if $\chi(-37) \ne 0$ and to $-1$ if $\chi(-37) = 0$; so $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_1)$ whenever $\chi(-37) \ne -1$
- [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions.md), applied to $f = f_1$ when $\chi(-37) \ne -1$ and $d > 4$: (C1)–(C4) hold with $M = 37^{\alpha} 139^{\beta} / 4\pi^2$ ($\alpha = 1$ or $\tfrac12$ as $37 \nmid d$ or $37 \mid d$; $\beta = 2$ or $0$ as $139 \nmid d$ or $139 \mid d$) and $\Psi(s) = L(f_1, s) L(f_1 \otimes \lambda, s) L_{139}(f_0 \otimes \chi_0\chi, s)$, where $L_{139}(f_0 \otimes \chi_0\chi, s) = (1 \pm 4 \cdot 139^{-s} + 139^{1 - 2s})^{-1}$ if $139 \mid d$ and $(\chi_0\chi)(139) = \pm 1$, and $1$ if $139 \nmid d$; as $\alpha$, $\beta$ and the sign take finitely many values, so does $(M, \Psi)$ (§4.2: "Lorsque $K$ varie, $M$ décrit un ensemble fini"). For $p \in P(d)$ prime to $37 \cdot 139$, this page gives $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$; the primes $37$ and $139$ are the expansion item below
- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md), for $c\, h(D) \ge \min\bigl(1, \prod_{p \in P(d)} |G_p(1)|/(1 + p^{-1})\bigr) \log d \ge \vartheta(d) \log d$ with $c$ the largest of the constants for the finitely many data $(M, \Psi)$, the last inequality because each factor of $\vartheta(d)$ lies in $(0, 1]$; then $C = \max(c, \log 37 + \log 4)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and its proof in §4.3 (pp. 320–321), with §1.4 a) (p. 312), §§2.1–2.2 (p. 313), §§4.1–4.2 (pp. 319–320) and Théorème 2 (p. 318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
