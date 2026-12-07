# Split primes below Oesterlé's parameter $U$

Let $-d$ be a [fundamental discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
with $d > 4$, let $K = \mathbb{Q}(\sqrt{-d})$, let
$\chi = \left(\frac{-d}{\cdot}\right)$ be the [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)
and let $h = h(-d)$ be the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md). Let $m$ be
the least integer $m \ge 1$ with $m^2 + m \ge h/2$ if $h \ne 4$, and $m = 3/2$ if $h = 4$, and put

$$U = \Bigl(\frac{\sqrt d}{2}\Bigr)^{1/m}.$$

Then there is at most one prime $p \le U$ with $\chi(p) = 1$, that is, split in $K$.

This is the first assertion of Oesterlé's Lemme 1 of §3.5 (a second lemma numbered 1, after the one of §3.3); he writes
"le plus petit entier", the integers $m \ge 1$ being meant. His other two assertions, that such a prime is at least $(d/4)^{1/h}$ and that
the largest prime divisor of $d$ is at least $U$, are [a split prime is at least $(|D|/4)^{1/h}$](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md) and
[the largest prime divisor of $d$ is at least $U$](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-u-le-sup-prime-factors.md).

The argument. Let $p \ne p'$ be two such primes and
$m' = \lfloor m \rfloor$. The series $\frac{1 + p^{-s}}{1 - p^{-s}} \cdot \frac{1 + p'^{-s}}{1 - p'^{-s}}$ is dominated by
$\zeta_K(s)/\zeta(2s)$, and its coefficient at $p^\ell p'^{\ell'}$ is $1$, $2$ or $4$ as none, one or both of
$\ell, \ell'$ are positive. For $\ell + \ell' \le m'$, $p^\ell p'^{\ell'} \le U^{m'} \le U^m = \sqrt d / 2$, as $U > 1$. Summing
these coefficients and bounding the sum of the $\nu_n$ with $n \le \sqrt d / 2$ by $h$ gives

$$1 + 2m' + 2m' + 4 \, \frac{m'(m' - 1)}{2} \le h,$$

that is, $2m'^2 + 2m' + 1 \le h$, which is false: if $h \ne 4$, $m' = m$ and $2m^2 + 2m \ge h$; if $h = 4$,
$m' = 1$ and $5 > 4$.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)

## Proof depends on

- [Domination of the Euler factors at split primes by $|\mu| \star \chi_D$](../../../zeta-l-functions/dedekind-zeta-functions/split-prime-euler-factors-le-abs-moebius.md), for the domination
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](dedekind-zeta-over-zeta-double-euler-product.md), for $\sum \nu_D(n) n^{-s} = \zeta_K(s)/\zeta(2s)$
- [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](zeta-over-zeta-double-reduced-forms.md), for $\nu_n = b_n$, the coefficients of the reduced-forms series
- [Small coefficients of the reduced-forms series and the class number](reduced-forms-series-small-coefficient-sum.md), for $\sum_{n \le \sqrt d / 2} \nu_n \le h$
- [Oesterlé's parameter `U`](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-m-spec.md), for the arithmetic of $m$ and $U$
- [A split prime is at least `(|D|/4)^{1/h}`](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md), for the second assertion of Oesterlé's Lemme 1
- [The largest prime divisor of `d` is at least `U`](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-u-le-sup-prime-factors.md), for the third assertion of Oesterlé's Lemme 1

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, the choice of $U$, Lemme 1 and its proof (p. 318), with §1.4 b) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
