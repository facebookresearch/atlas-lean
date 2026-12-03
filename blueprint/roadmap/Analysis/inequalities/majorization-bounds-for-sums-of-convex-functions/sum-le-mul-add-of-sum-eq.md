# Greedy bound for sums of a convex function

Let $f : \mathbb{R} \to \mathbb{R}$ be convex
on $[0, M]$ with $f(0) = 0$, let $x_i \in [0, M]$ for every $i$ in a finite set $s$, and suppose
that $\sum_{i \in s} x_i = q \cdot M + r$ for a natural number $q$ and a real
$r \in [0, M]$. Then

$$\sum_{i \in s} f(x_i) \le q \cdot f(M) + f(r).$$

The right side is the sum of the values of $f$ at the entries of the greedy vector
$(M, \dots, M, r)$, with $q$ entries $M$.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, prove the case $\sum_{i \in s} x_i = 1$, with
$M$ the largest $x_i$, $q = \lfloor 1/M \rfloor$ and $r = 1 - q \cdot M$, for $f$ continuous
and convex on $[0, \infty)$: Theorem 3.9 for $f$ nonnegative on $[0, 1]$ and $x$ of length
$I \ge 2$ (so $1/I \le M \le 1$), and Theorem 3.2(ii) for $f$ nonnegative on $[0, \infty)$,
with $p \mapsto \sum_i f(p_i)$ bounded on the vectors with finitely many nonzero nonnegative
entries that sum to $1$, and $M < 1$.
