# One-dimensional complementarity problems

For $T = 1$, a [linear complementarity problem](linear-complementarity-problem.md) $(q, M)$ has scalars $q, M \in \mathbb R$, and a solution is $y \in \mathbb R$ with $y \ge 0$,
$q + My \ge 0$ and $y(q + My) = 0$. Then:

1. If $M > 0$, there is a unique solution for every $q$: $y = 0$ if $q > 0$, and $y = -q/M$ if $q \le 0$.
2. If $M = 0$, a solution exists if and only if $q \ge 0$. It is unique if $q > 0$, and every $y \ge 0$ is a solution if $q = 0$.
3. If $M < 0$, there are exactly two solutions, $y = 0$ and $y = -q/M > 0$, if $q > 0$; the unique solution is $y = 0$ if $q = 0$; and there is no solution
    if $q < 0$.

*Proof.* If $y > 0$, complementarity forces $q + My = 0$; if $y = 0$, the conditions reduce to $q \ge 0$.

- *Case $M > 0$.* If $q > 0$, any $y \ge 0$ gives $q + My > 0$, so $y = 0$. If $q \le 0$, $y = 0$ is a solution only when $q = 0$, and $y > 0$ needs $y = -q/M$,
    which is positive when $q < 0$; for $q = 0$ both descriptions give $y = 0$.

- *Case $M = 0$.* Then $q + My = q$, so a solution needs $q \ge 0$; complementarity gives $y = 0$ if $q > 0$ and holds for every $y \ge 0$ if $q = 0$.
- *Case $M < 0$.* If $q > 0$, $y = 0$ is a solution, and $y > 0$ needs $y = -q/M > 0$, which is one. If $q = 0$, $y > 0$ would need $y = 0$, so $y = 0$ is the
    only solution. If $q < 0$, $q + My \le q < 0$ for all $y \ge 0$. $\square$

In the source's interpretation, $M$ is the impact response of the bounded variable to a contemporaneous shock to the bounded equation, so
this case already exhibits uniqueness, non-existence and multiplicity. The source's analysis of the case $T = 2$ is not stated here.

## Depends on

- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix C.3, LCPs of size 1 (appendix p.13).
