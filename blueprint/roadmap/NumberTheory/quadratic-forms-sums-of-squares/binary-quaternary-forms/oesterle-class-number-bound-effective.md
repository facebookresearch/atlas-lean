# Oesterlé's class number bound up to a constant

There is a real number $C > 0$ such that for every fundamental discriminant $D < 0$, with $d = |D|$,

$$\vartheta(d) \log d \le C\, h(D), \qquad \vartheta(d) = \prod_{p \in P(d)} \left(1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}\right),$$

where $P(d)$ is the set of primes dividing $d$ other than the largest one (the empty product being
$1$), $\log$ is the natural logarithm and $h(D)$ is the Gauss class number of $D$.

This is Oesterlé's Théorème 1 without its effectivity clause. Théorème 1 asserts moreover that $C$ is
effectively computable: his proof produces $C$ from the constants of [Goldfeld's
criterion](goldfeld-oesterle-class-number-criterion.md) for finitely many explicit data. The statement
above asserts only that $C$ exists. Effectivity is a property of Oesterlé's proof, recorded by
[Oesterlé's admissible constant](oesterle-class-number-lower-bound.md) $C = 7000$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the discriminants $d$ divisible by $37$ or $139$ with $\chi(-37) \ne -1$. Oesterlé's §4.3 applies the
  common-prime construction of his §4.2 to them, with $M = 37^{\alpha} 139^{\beta}/4\pi^2$ ($\alpha = 1$ or $\tfrac12$
  as $37 \nmid d$ or $37 \mid d$; $\beta = 2$ or $0$ as $139 \nmid d$ or $139 \mid d$), and with $\Psi$ taking at $139$,
  when $139 \mid d$, the Euler factor of the newform $f_0 \otimes \chi'$, where $\chi'$ is the primitive character
  inducing $\chi_0 \chi$ (the product of the two characters extended by zero vanishes at $139$). As printed
  that $\Psi$ fails (C1) at $139$ (see the page of Goldfeld's conditions, with $d = 695$). A good expansion
  states a sourced treatment of these discriminants, with the Euler factors $G_{37}$ and $G_{139}$ and the
  bound $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for $p \in P(d)$ dividing $37 \cdot 139$, each
  with a source or a recorded computation.

The other steps are covered by the pages below.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Prime number](../../primes-primality/prime-number.md), for $P(d)$

## Proof depends on

The proof is Oesterlé's §4.3. Let $\chi = \left(\frac{D}{\cdot}\right)$, so $\chi(-1) = -1$.

- [A split prime to the power of the class number is at least $|D|/4$](../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md), with $p = 37$: if $\chi(37) = 1$, that is $\chi(-37) = -1$, then $37^{h(D)} \ge d/4$, that is $h(D) \log 37 \ge \log(d/4)$, so $\vartheta(d) \log d \le \log d \le h(D) \log 37 + \log 4 \le (\log 37 + \log 4)\, h(D)$; for $d \in \{3, 4\}$, $\vartheta(d) = 1$, $h(D) = 1$ and $\log d \le \log 4$
- [Class numbers of the discriminants $-3$, $-4$ and $-12$](kronecker-s-class-number-sums/gauss-class-number-small.md), for $h(-3) = h(-4) = 1$
- [Gross–Zagier: a weight-two newform whose $L$-function vanishes to order three](../../arithmetic-geometry/gross-zagier-triple-zero-twist-37.md), for the newform $f_1 = f_0 \otimes \chi_0$ of level $37 \cdot 139^2$ with $\operatorname{ord}_{s=1} L(f_1, s) = 3$, $\varepsilon(f_0) = 1$ and $\varepsilon(f_1) = -1$
- [Twists of weight-two newforms by quadratic characters](../../modular-forms-q-series/modular-forms/quadratic-twist-of-newform.md), for $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_0 \otimes \chi_0\chi)$, equal to $\chi_0\chi(-37) = -\chi(-37)$ if $\chi(-37) \ne 0$ and to $-1$ if $\chi(-37) = 0$; so $\varepsilon(f_1 \otimes \chi) = \varepsilon(f_1)$ whenever $\chi(-37) \ne -1$
- [Newforms whose $L$-function vanishes to order at least three satisfy Goldfeld's conditions](../../modular-forms-q-series/modular-forms/newform-goldfeld-oesterle-conditions.md), applied to $f = f_1$ when $\chi(-37) \ne -1$, $d > 4$ and $d$ is prime to $37 \cdot 139$: (C1)–(C4) hold for the single datum $M = 37 \cdot 139^2 / 4\pi^2$, $\Psi(s) = L(f_1, s) L(f_1 \otimes \lambda, s)$, and, as $f_1$ is the newform of an elliptic curve over $\mathbb{Q}$ and so has integer coefficients, $|G_p(1)|/(1 + p^{-1}) \ge 1 - \lfloor 2\sqrt p \rfloor/(p + 1)$ for every $p \in P(d)$; the discriminants divisible by $37$ or $139$ are the item of the `## Expansion` section above
- [Oesterlé's form of Goldfeld's class number criterion](goldfeld-oesterle-class-number-criterion.md), for $c\, h(D) \ge \min\bigl(1, \prod_{p \in P(d)} |G_p(1)|/(1 + p^{-1})\bigr) \log d \ge \vartheta(d) \log d$ with $c$ the constant of the datum $(M, \Psi)$ (of the finitely many data once the expansion item is done), the last inequality because each factor of $\vartheta(d)$ lies in $(0, 1]$; then $C = \max(c, \log 37 + \log 4)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, Théorème 1 (p. 310) and its proof in §4.3 (pp. 320–321), with §1.4 a) (p. 312), §§2.1–2.2 (p. 313), §§4.1–4.2 (pp. 319–320) and Théorème 2 (p. 318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). The displayed formulas are legible in the page images of the Numdam scan; its text layer omits them.
- Guy Fowler, *Some uniform effective results on André–Oort for sums of powers in* $\mathbb{C}^n$, Math. Proc. Cambridge Philos. Soc. 180 (2026), 607–641, [proof of Proposition 2.6, p. 615](https://doi.org/10.1017/S0305004125101825), which quotes Théorème 1 and §5.1 as $h(D) \ge (\log|D|/7000) \prod_{p \in P(|D|)} (1 - \lfloor 2\sqrt p \rfloor/(p + 1))$; this gives the statement with $C = 7000$.
