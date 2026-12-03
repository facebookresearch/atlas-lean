# Majorization bounds on homozygosity given the most frequent allele

A *frequency vector* is a sequence $p : \mathbb{N} \to \mathbb{R}$ with $p_i \ge 0$, $p_{i+1} \le p_i$, finitely many nonzero terms and $\sum_i p_i = 1$: the allele frequencies at a locus in decreasing order, indexed from $0$. Its largest term is $M = p_0$, and it has *at most $I$ alleles* when $p_i = 0$ for $i \ge I$. Write $\lfloor x \rfloor$, $\lceil x \rceil$ and $\{x\} = x - \lfloor x \rfloor$ for the floor, the ceiling and the fractional part, and $F(p) = \sum_i f(p_i)$ for $f : \mathbb{R} \to \mathbb{R}$.

1. If $f$ is convex on $[0, \infty)$, $f(0) = 0$ and $f \ge 0$ on $[0, 1]$, then every frequency vector satisfies

    $$f(M) \le F(p) \le \lfloor 1/M \rfloor\, f(M) + f\bigl(\{1/M\}\, M\bigr).$$

2. If $f(0) = 0$ and $0 < M \le 1$, the vector $g$ with $g_i = M$ for $i + 1 < \lceil 1/M \rceil$, $g_i = 1 - (\lceil 1/M \rceil - 1)\, M$ for $i + 1 = \lceil 1/M \rceil$ and $g_i = 0$ otherwise is a frequency vector with $g_0 = M$, and $F(g) = \lfloor 1/M \rfloor\, f(M) + f\bigl(\{1/M\}\, M\bigr)$.

3. If $f$ is as in 1, then every frequency vector with at most $I \ge 2$ alleles satisfies

    $$f(M) + (I - 1)\, f\Bigl(\frac{1 - M}{I - 1}\Bigr) \le F(p) \le \lfloor 1/M \rfloor\, f(M) + f\bigl(\{1/M\}\, M\bigr).$$

4. If $f(0) = 0$, $I \ge 2$ and $1/I \le M \le 1$, the vector $u$ with $u_0 = M$, $u_i = (1 - M)/(I - 1)$ for $1 \le i < I$ and $u_i = 0$ for $i \ge I$ satisfies $u_i \ge 0$ and $u_{i+1} \le u_i$, has at most $I$ alleles, sums to $1$, has $u_0 = M$, and $F(u) = f(M) + (I - 1)\, f\bigl((1 - M)/(I - 1)\bigr)$.

5. For $\alpha > 1$ and $J_\alpha(p) = \sum_i p_i^\alpha$, every frequency vector satisfies

    $$M^\alpha \le J_\alpha(p) \le \lfloor 1/M \rfloor\, M^\alpha + \bigl(\{1/M\}\, M\bigr)^\alpha;$$

    the upper bound is attained exactly when $p_i = M$ for $i < \lfloor 1/M \rfloor$, $p_i = 1 - \lfloor 1/M \rfloor\, M$ for $i = \lfloor 1/M \rfloor$ and $p_i = 0$ otherwise, and the lower bound exactly when $M = 1$.

6. For $0 < M \le 1$, $\lfloor 1/M \rfloor\, M^2 + \bigl(\{1/M\}\, M\bigr)^2 = 1 - M\,(\lceil 1/M \rceil - 1)\,(2 - \lceil 1/M \rceil\, M)$.

7. Every frequency vector with at most $I \ge 2$ alleles has homozygosity

    $$J(p) = \sum_i p_i^2 \ge \frac{I M^2 - 2M + 1}{I - 1},$$

    with equality exactly when $p_i = (1 - M)/(I - 1)$ for $1 \le i < I$.

## Remarks

Aw and Rosenberg state these results for continuous convex $f$ with $f(0) = 0$: items 1 and 2 in Theorem 3.2, for $f$ continuous, convex and nonnegative on $[0, \infty)$, $F$ bounded on frequency vectors and $M < 1$; items 3 and 4 in Theorem 3.9, for $f$ continuous and convex on $[0, \infty)$ and nonnegative on $[0, 1]$; item 5 in Corollary 3.5; item 6 in the computation after Theorem 3.2 that derives Theorem 3.1, there for $M < 1$; and item 7 in Theorem 3.8, for $M < 1$. The statement above assumes no continuity of $f$ and no bound on $F$ (the sums are finite), allows $M = 1$, and asks $f \ge 0$ only on $[0, 1]$ for item 1. Items 2 and 4 say that the upper bound of items 1 and 3 and the lower bound of item 3 are attained, and items 6 and 7 are the case $\alpha = 2$, the homozygosity $J$.

## Expansion

A vector $v$ majorizes $w$ ($v \succ w$) if they have the same sum and the partial sums of their decreasing rearrangements satisfy $\sum_{i \le k} v_{[i]} \ge \sum_{i \le k} w_{[i]}$ for all $k$. By Karamata's inequality, $v \succ w$ implies $\sum f(v_i) \ge \sum f(w_i)$ for convex $f$, i.e. $F$ is Schur-convex (Aw–Rosenberg, Corollary 2.4 and Theorem 2.5). Among vectors with first entry $M$ and entries at most $M$, the greedy vector $(M, \dots, M, 1 - (\lceil 1/M \rceil - 1)M, 0, \dots)$ majorizes every other one, while $(M, \tfrac{1-M}{I-1}, \dots)$ is majorized by every vector of length $I$ with first entry $M$; this gives the upper bounds in items 1 and 3 and the lower bound in item 3, which the vectors of items 2 and 4 attain. Without a length bound the remaining mass $1 - M$ can be spread arbitrarily thinly. The lower bound $F(p) \ge f(M)$ holds because $f \ge 0$ on $[0,1]$ makes every tail term $f(p_i)$, $i \ge 1$, nonnegative; the superadditivity estimate $f(\sum x_i) \ge \sum f(x_i)$, which follows from convexity and $f(0) = 0$, bounds the tail from above, $\sum_{i \ge 1} f(p_i) \le f(1 - M)$. When moreover $f'(0^+) = 0$, as for $f(x) = x^\alpha$ with $\alpha > 1$, spreading the remaining mass thinly drives $\sum_{i \ge 1} f(p_i)$ to $0$, so $f(M)$ is the infimum, approached, and for $M<1$ not attained when $f$ is strictly convex (Aw–Rosenberg, Theorem 3.2); without that condition the bound need not be sharp (for $f(x) = x$, $F \equiv 1 > f(M)$). Item 5's bounds are the case $f(x) = x^\alpha$ of item 1. For $\alpha = 2$, items 5 and 6 give Theorem 2 of Rosenberg and Jakobsson (2008) (Aw–Rosenberg Theorem 3.1) for finitely many alleles, and item 7, whose bound is the case $f(x) = x^2$ of items 3 and 4, gives with items 3, 5 and 6 Theorem 2 of Reddy and Rosenberg (2012) (Aw–Rosenberg Theorem 3.8).

## Sources

- A. J. Aw, N. A. Rosenberg, "Bounding measures of genetic similarity and diversity using majorization", *Journal of Mathematical Biology* 77 (2018), 711–737, Sections 2–3 (Definition 2.2, Theorem 2.3, Corollary 2.4, Theorems 2.5, 3.1, 3.2, Lemma 3.3, Corollary 3.5, Theorems 3.8–3.9), <https://doi.org/10.1007/s00285-018-1226-x> (PMC6133051).
- N. A. Rosenberg, M. Jakobsson, "The relationship between homozygosity and the frequency of the most frequent allele", *Genetics* 179 (2008), 2027–2036, Theorem 2, <https://doi.org/10.1534/genetics.107.084772>.
- S. B. Reddy, N. A. Rosenberg, "Refining the relationship between homozygosity and the frequency of the most frequent allele", *Journal of Mathematical Biology* 64 (2012), 87–108, Theorem 2, <https://doi.org/10.1007/s00285-011-0406-8>.
