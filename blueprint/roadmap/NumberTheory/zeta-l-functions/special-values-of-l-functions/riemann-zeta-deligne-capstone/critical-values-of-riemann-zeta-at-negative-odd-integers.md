# Exact critical values of the Riemann zeta function at negative odd integers

For every integer $k \ge 1$, the critical value $\zeta(1 - 2k)$ equals $-B_{2k}/(2k) \in \mathbb{Q}^\times$, with explicit evaluations $\zeta(-1) = -1/12$ for $k = 1$ and $\zeta(-3) = 1/120$ for $k = 2$, confirming Deligne's prediction with trivial period $c^+(\mathbb{Q}(1 - 2k)) \sim 1$.

**Theorem (Worked critical values at negative odd integers).** Let $k \ge 1$ be an integer and let $B_{2k} \in \mathbb{Q}^\times$ denote the $2k$-th Bernoulli number. Then:

1. the meromorphic continuation of $\zeta(s)$ at the negative odd integer $s = 1 - 2k$ satisfies

$$
\zeta(1 - 2k) = -\frac{B_{2k}}{2k} \in \mathbb{Q}^\times;
$$

2. in particular, for $k = 1$ ($B_2 = 1/6$) and $k = 2$ ($B_4 = -1/30$),

$$
\zeta(-1) = -\frac{B_2}{2} = -\frac{1}{12}, \qquad \zeta(-3) = -\frac{B_4}{4} = \frac{1}{120};
$$

3. the denominator $2k$ is strictly positive, $B_{2k} \ne 0$ has sign $(-1)^{k+1}$, and the rationality $\zeta(1 - 2k) \in \mathbb{Q}^\times$ matches Deligne's period prediction $L(\mathbb{Q}(1 - 2k), 0) / c^+(\mathbb{Q}(1 - 2k)) \in \mathbb{Q}$ with $c^+(\mathbb{Q}(1 - 2k)) \equiv 1 \pmod{\mathbb{Q}^\times}$.

## Proof sketch

Substituting the odd natural number $m = 2k - 1 \ge 1$ into $\zeta(-m) = (-1)^m B_{m+1}/(m+1)$ gives $(-1)^{2k-1} = -1$ and $m + 1 = 2k$, hence $\zeta(1 - 2k) = -B_{2k}/(2k)$. From the Bernoulli recurrence $\sum_{j=0}^{r} \binom{r+1}{j} B_j = 0$ ($r \ge 1$) with $B_0 = 1$, one computes $B_1 = -1/2$, $B_2 = 1/6$, $B_3 = 0$, $B_4 = -1/30$, whence $\zeta(-1) = -(1/6)/2 = -1/12$ and $\zeta(-3) = -(-1/30)/4 = 1/120$. Nonvanishing follows from the functional equation and $\zeta(2k) > 0$.

## Depends on

- [Riemann zeta values at non-positive integers via Bernoulli numbers](riemann-zeta-negative-integers-bernoulli.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)

## Proof depends on

- [Riemann zeta values at non-positive integers via Bernoulli numbers](riemann-zeta-negative-integers-bernoulli.md)
- [Even zeta values and Bernoulli numbers](../../riemann-zeta/zeta-even-integers-bernoulli.md)

## Sources

- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter VII, §1, Corollary 1.8, <https://doi.org/10.1007/978-3-662-03983-0>.
- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §6.1, <https://doi.org/10.1090/pspum/033.2/546622>.
