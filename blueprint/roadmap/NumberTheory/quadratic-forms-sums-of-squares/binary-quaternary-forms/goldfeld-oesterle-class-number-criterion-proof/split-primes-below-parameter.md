# Split primes below Oesterlé's parameter $U$

Let $-d$ be a [fundamental discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
with $d > 4$, let $K = \mathbb{Q}(\sqrt{-d})$, let
$\chi = \left(\frac{-d}{\cdot}\right)$ be the [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)
and let $h = h(-d)$ be the [Gauss class number](../kronecker-s-class-number-sums/gauss-class-number.md). Let $m$ be
the least integer $m \ge 1$ with $m^2 + m \ge h/2$ if $h \ne 4$, and $m = 3/2$ if $h = 4$, and put

$$U = \Bigl(\frac{\sqrt d}{2}\Bigr)^{1/m}.$$

Then:

1. there is at most one prime $p \le U$ with $\chi(p) = 1$, that is, split in $K$;
2. if $p$ is such a prime, then $p \ge (d/4)^{1/h}$;
3. the largest prime divisor of $d$ is at least $U$.

This is Oesterlé's Lemme 1 of §3.5 (a second lemma numbered 1, after the one of §3.3); he writes
"le plus petit entier", the integers $m \ge 1$ being meant, and "supérieur à $U$" in 3.

The argument. For 1, let $p \ne p'$ be two such primes and
$m' = \lfloor m \rfloor$. The series $\frac{1 + p^{-s}}{1 - p^{-s}} \cdot \frac{1 + p'^{-s}}{1 - p'^{-s}}$ is dominated by
$\zeta_K(s)/\zeta(2s)$, and its coefficient at $p^\ell p'^{\ell'}$ is $1$, $2$ or $4$ as none, one or both of
$\ell, \ell'$ are positive. For $\ell + \ell' \le m'$, $p^\ell p'^{\ell'} \le U^{m'} \le U^m = \sqrt d / 2$, as $U > 1$. Summing
these coefficients and bounding the sum of the $\nu_n$ with $n \le \sqrt d / 2$ by $h$ gives

$$1 + 2m' + 2m' + 4 \, \frac{m'(m' - 1)}{2} \le h,$$

that is, $2m'^2 + 2m' + 1 \le h$, which is false: if $h \ne 4$, $m' = m$ and $2m^2 + 2m \ge h$; if $h = 4$,
$m' = 1$ and $5 > 4$. For 2, $p^h \ge d/4$. For 3, let $T$ be the number of prime divisors of $d$; as
$2^{T - 1}$ divides $h$, $T \le 2m$ (if $h = 4$, $T \le 3$; if $h \ne 4$ and $m = 1$, then $h \le 3$ and $T \le 2$;
if $m \ge 2$, $2^{T - 1} \le h \le 2m^2 + 2m < 2^{2m}$). As $d$ or $d/4$ is squarefree, $d/4$ is at most the
product of the distinct primes dividing $d$, so the largest of them is at least
$(d/4)^{1/T} \ge (d/4)^{1/(2m)} = U$.

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md), for $\chi$
- [Gauss class number of a discriminant](../kronecker-s-class-number-sums/gauss-class-number.md)

## Proof depends on

- [Domination of the Euler factors at split primes by $|\mu| \star \chi_D$](../../../zeta-l-functions/dedekind-zeta-functions/split-prime-euler-factors-le-abs-moebius.md), for the domination in 1
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](dedekind-zeta-over-zeta-double-euler-product.md), for $\sum \nu_D(n) n^{-s} = \zeta_K(s)/\zeta(2s)$ in 1
- [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](zeta-over-zeta-double-reduced-forms.md), for $\nu_n = b_n$, the coefficients of the reduced-forms series, in 1
- [Small coefficients of the reduced-forms series and the class number](reduced-forms-series-small-coefficient-sum.md), for $\sum_{n \le \sqrt d / 2} \nu_n \le h$ in 1
- [A split prime to the power of the class number is at least $|D|/4$](../../../algebraic-number-theory/quadratic-fields/split-prime-power-class-number-bound.md), for $p^h \ge d/4$ in 2
- [Genus theory bound on the prime divisors of a fundamental discriminant](../genus-two-power-dvd-class-number.md), for $2^{T - 1} \mid h$ in 3
- [Fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/is-fundamental-discriminant.md), for $d$ or $d/4$ squarefree in 3
- [Oesterlé's parameter `U`](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-m-spec.md), for the arithmetic of $m$ and $U$ in 1 and 3

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, the choice of $U$, Lemme 1 and its proof (p. 318), with §1.4 a) and b) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
