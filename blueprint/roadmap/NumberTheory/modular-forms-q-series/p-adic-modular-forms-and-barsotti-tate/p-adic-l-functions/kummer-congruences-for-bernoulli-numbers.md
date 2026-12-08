# Kummer congruences for Bernoulli numbers

For an odd prime $p$ and positive even integers $2k, 2k'$ not divisible by $p - 1$, if $2k \equiv 2k' \pmod{(p - 1)p^n}$ then the Euler-factor-modified Bernoulli ratios $(1 - p^{2k-1}) B_{2k}/(2k)$ and $(1 - p^{2k'-1}) B_{2k'}/(2k')$ are $p$-integral and congruent modulo $p^{n+1}$.

**Theorem (Kummer's congruences).** Let $p$ be an odd prime, let $n \ge 0$ be an integer, and let $2k, 2k' \ge 2$ be positive even integers such that $(p - 1) \nmid 2k$ and

$$
2k \equiv 2k' \pmod{(p - 1) p^n}.
$$

Then both $(1 - p^{2k-1}) \frac{B_{2k}}{2k}$ and $(1 - p^{2k'-1}) \frac{B_{2k'}}{2k'}$ lie in $\mathbb{Z}_{(p)}$ (their denominators are coprime to $p$), and

$$
\bigl(1 - p^{2k - 1}\bigr)\,\frac{B_{2k}}{2k} \;\equiv\; \bigl(1 - p^{2k' - 1}\bigr)\,\frac{B_{2k'}}{2k'} \pmod{p^{n + 1}}.
$$

More generally, for any primitive Dirichlet character $\chi$ of conductor $f$ and any integer $c > 1$ coprime to $p f$, the regularized generalized Bernoulli numbers $(1 - \chi(c) c^k)(1 - \chi(p) p^{k-1}) \frac{B_{k, \chi}}{k}$ are $p$-integral for all $k \ge 1$ and satisfy the corresponding Kummer congruences modulo $p^{n+1}$ whenever $k \equiv k' \pmod{(p - 1)p^n}$ (including the case $(p - 1) \mid 2k$ after regularization by $1 - c^k$).

## Proof sketch

By the von Staudt–Clausen theorem, when $(p - 1) \nmid 2k$, $B_{2k} \in \mathbb{Z}_{(p)}$ (and Adams's theorem shows $B_{2k}/(2k) \in \mathbb{Z}_{(p)}$). Expressing $(1 - c^{2k})(1 - p^{2k-1})\frac{B_{2k}}{2k} = \int_{\mathbb{Z}_p^\times} x^{2k-1}\,d\mu_{1, c}(x)$ as a $p$-adic integral against the bounded $\mathbb{Z}_p$-valued Mazur Bernoulli measure $\mu_{1, c}$ on $\mathbb{Z}_p^\times$ immediately gives the congruence: since $x^{2k-1} \equiv x^{2k'-1} \pmod{p^{n+1}}$ for every $x \in \mathbb{Z}_p^\times$ whenever $2k \equiv 2k' \pmod{(p - 1)p^n}$ (by Euler's theorem on $(\mathbb{Z}/p^{n+1}\mathbb{Z})^\times$), integrating against $\mu_{1, c}$ yields congruence of the regularized values modulo $p^{n+1}$; choosing $c$ to be a primitive root modulo $p^2$ makes $1 - c^{2k} \in \mathbb{Z}_p^\times$ when $(p-1) \nmid 2k$, allowing division by $1 - c^{2k}$.

## Depends on

- [Von Staudt–Clausen theorem](../../../special-numbers/bernoulli-numbers/identities-for-bernoulli-numbers/von-staudt-clausen.md)
- [Even zeta values and Bernoulli numbers](../../../zeta-l-functions/riemann-zeta/zeta-even-integers-bernoulli.md)
- [The p-adic integers](../../../p-adic-numbers/p-adic-integers.md)

## Proof depends on

- [Von Staudt–Clausen theorem](../../../special-numbers/bernoulli-numbers/identities-for-bernoulli-numbers/von-staudt-clausen.md)
- [p-adic measures, the Amice transform, and the Mazur Bernoulli measure](mazur-measure-and-amice-transform.md)

## Sources

- Lawrence C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83, Springer, 1997, Chapter 5, §5.2, Corollary 5.14, <https://doi.org/10.1007/978-1-4612-1934-7>.
- Neal Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., Graduate Texts in Mathematics 58, Springer, 1984, Chapter II, §2–§6, <https://doi.org/10.1007/978-1-4612-1112-9>.
