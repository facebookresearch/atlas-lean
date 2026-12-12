# Computing a swaps preference is a linear ordering problem

Let $X$ be a finite set with at least two elements, with collections of observations $F$ and preferences $\mathcal P$ as on the page [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md), and the swaps preferences as on the page [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md). A *linear ordering problem* on $X$ with costs $c_{xy} \ge 0$, one for each ordered pair of distinct $x, y \in X$, asks for the $P \in \mathcal P$ minimizing $\sum_{x \mathrel P y} c_{xy}$.

**Proposition.**

1. For $f \in F$ let $c_{xy} = \sum_{A \supseteq \{x, y\}} f(A, y)$. Then

    $$\sum_{(A, a)} f(A, a)\, |\{x \in A : x \mathrel P a\}| = \sum_{x \mathrel P y} c_{xy}$$

    for every $P \in \mathcal P$, so the swaps preferences of $f$ are the solutions of the linear ordering problem with costs $c$.

2. For costs $c_{xy} \ge 0$ with total $c = \sum_{x \ne y} c_{xy} > 0$, let $f(\{x, y\}, y) = c_{xy} / c$ for $x \ne y$ and $f = 0$ on all other observations. Then $f \in F$, and the solutions of the linear ordering problem with costs $(c_{xy})$ are the swaps preferences of $f$.

## Depends on

- [Inconsistency indices and their axioms](inconsistency-indices-and-their-axioms.md)
- [The swaps index recovers a monotone preference](swaps-index-recovers-monotone-preference.md)

## Proof depends on

None beyond the statement prerequisites.

1. *Part 1.* Exchanging the order of summation,

    $$\sum_{(A, a)} f(A, a) \sum_{x \in A,\ x \mathrel P a} 1 = \sum_{x \mathrel P y} \sum_{A \supseteq \{x, y\}} f(A, y) = \sum_{x \mathrel P y} c_{xy}.$$

2. *Part 2.* The values of $f$ are nonnegative and sum to $1$. Only binary menus carry mass, and on $(\{x, y\}, y)$ the count $|\{z \in \{x, y\} : z \mathrel P y\}|$ is $1$ if $x \mathrel P y$ and $0$ otherwise, so

    $$\sum_{(A, a)} f(A, a)\, |\{z \in A : z \mathrel P a\}| = \frac1c \sum_{x \mathrel P y} c_{xy},$$

    which has the same minimizers.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), 1278–1310, <https://doi.org/10.1086/683838>, Appendix C (the linear ordering problem and Proposition 8 with its proof), pp. 1306–1307.
    - The page takes the costs of a linear ordering problem nonnegative with a positive total, so that part 2 gives a collection of observations.
