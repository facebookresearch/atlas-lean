# Small transfers make an environment economic

Let $n \ge 3$, preferences be separable, and $\tilde A$ be an outcome space with utilities $\tilde u_i(\tilde a, \theta)$. Let $X \subseteq \mathbb{R}^n$ be a set of transfer vectors with $(0, \dots, 0) \in X$ such that for every $t \in X$ there are $\tilde t \in X$ and two players $i \neq j$ with $\tilde t_i > t_i$ and $\tilde t_j > t_j$; for instance budget-balanced transfers bounded by some $k > 0$. With outcomes $A = \tilde A \times X$ and utilities $u_i((\tilde a, t), \theta) = \tilde u_i(\tilde a, \theta) + t_i$, the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md) is economic, and every social choice function $\tilde f$ on $\tilde A$ extends to $f(\theta) = (\tilde f(\theta), 0)$.

## Proof sketch

With separable preferences, $(a, e_i)$ maximizes $U_i$ only if $a$ maximizes $u_i(\cdot, \theta)$. Given $a = (\tilde a, t)$, choose $\tilde t$ and $i \neq j$ as in the assumption; then $(\tilde a, \tilde t)$ gives both $i$ and $j$ strictly more, so neither top-ranks $a$, and at most $n - 2$ players top-rank any outcome-evidence pair.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, footnote 17 (p. 335).
