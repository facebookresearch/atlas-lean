# Comparing the products over $P_U(d)$ and $P(d)$

Let $P$ be a finite set of primes, let $U \ge 4$, and for each $p \in P$ let
$G_p(s) = \dfrac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$ be an [Euler factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md) with
complex numbers $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ of absolute value at most $\sqrt p$. Then

$$\prod_{p \in P} \frac{|G_p(1)|}{1 + p^{-1}} \le \Bigl(\prod_{p \in P,\ p < U} |G_p(1)|\Bigr) \Bigl(\prod_{p \in P} \Bigl(1 + \frac1p\Bigr)\Bigr)^{-1} \Bigl(\frac{1 + U^{-1/2}}{1 - U^{-1/2}}\Bigr)^{2|P|}.$$

For $-d$ a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md) and $P = P(d)$, the set of primes dividing $d$ other than the largest
one, the last factor is at most $\bigl(\frac{1 + U^{-1/2}}{1 - U^{-1/2}}\bigr)^{2 \log_2 h(-d)}$, as $P(d)$ has at most $\log_2 h(-d)$ elements
([genus theory](../../genus-two-power-dvd-class-number.md)); this consequence is not part of the statement.

The argument (recomputed). For $p \ge U$, $|\alpha_p p^{-1}|, \dots, |\beta'_p p^{-1}| \le p^{-1/2} \le U^{-1/2} \le \frac12$, so
$|G_p(1)| \le (1 + U^{-1/2})^2/(1 - U^{-1/2})^2$; multiply over the primes of $P$ not below $U$, of which there are at most $|P|$, and
divide by $\prod_{p \in P} (1 + p^{-1})$.

## Depends on

- [Euler Factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md), for $G_p$
- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for $P(d)$
- [Gauss class number of a discriminant](../../kronecker-s-class-number-sums/gauss-class-number.md)

## Proof depends on

- [Genus theory bound on the prime divisors of a fundamental discriminant](../../genus-two-power-dvd-class-number.md), for $|P(d)| \le \log_2 h(-d)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (p. 318), $P(d)$ and the Euler factors $G_p$ in (3.5.2)–(3.5.4), and Théorème 2 (p. 318), whose product runs over $P(d)$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
