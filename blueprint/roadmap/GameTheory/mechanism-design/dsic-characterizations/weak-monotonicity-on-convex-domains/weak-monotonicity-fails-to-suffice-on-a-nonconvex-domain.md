# Weak monotonicity fails to suffice on a nonconvex domain

Convexity cannot be dropped from [the single player theorem](nonnegative-two-cycles-imply-nonnegative-cycles-on-convex-domains.md). Take outcomes $a, b, c$ and the domain in $\mathbb R^3$ formed by the boundary of the triangle with vertices $x = (0, 1, -1)$, $y = (-1, 0, 1)$ and $z = (1, -1, 0)$, assigning $a$ to $x$ and the open segment from $z$ to $x$, $b$ to $y$ and the open segment from $x$ to $y$, and $c$ to $z$ and the open segment from $y$ to $z$. Then

$$
\delta_{ab} = \delta_{bc} = \delta_{ca} = -1, \qquad \delta_{ba} = \delta_{cb} = \delta_{ac} = 1,
$$

so the nonnegative two-cycle property holds, but the cycle $a \to b \to c \to a$ has weight $-3$ and $f$ is not truthful.

## Depends on

- [Outcome graphs of social choice functions](outcome-graphs-of-social-choice-functions.md)

## Proof depends on

- [Truthfulness is decided by local subfunctions](truthfulness-is-decided-by-local-subfunctions.md)

## Sources

- Michael Saks and Lan Yu, "Weak Monotonicity Suffices for Truthfulness on Convex Domains", Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005), 286–293, doi:10.1145/1064009.1064040, Section 7, the first example (p. 292).
