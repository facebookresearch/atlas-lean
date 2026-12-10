# Equality in the greedy bound for sums of a strictly convex function

Let
$f : \mathbb{R} \to \mathbb{R}$ be strictly convex on $[0, M]$ with $f(0) = 0$, let
$x_i \in [0, M]$ for every $i$ in a finite set $s$, and suppose that
$\sum_{i \in s} x_i = q \cdot M + r$ for a natural number $q$ and a real $r \in [0, M)$. Then

$$\sum_{i \in s} f(x_i) = q \cdot f(M) + f(r)$$

if and only if every $x_i$ is $0$, $r$ or $M$ and exactly $q$ of the $x_i$ equal $M$. Given the
sum, these conditions say that the nonzero $x_i$ are the nonzero entries of the greedy vector
$(M, \dots, M, r)$, with $q$ entries $M$, in some order.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, Theorem 3.2, show for a strictly convex,
continuous $f$ that is nonnegative on $[0, \infty)$, with $p \mapsto \sum_i f(p_i)$ bounded on
the vectors with finitely many nonzero nonnegative entries that sum to $1$, that among the
decreasingly ordered such vectors with first entry $M \in (0, 1)$, only the greedy vector
attains the bound.
