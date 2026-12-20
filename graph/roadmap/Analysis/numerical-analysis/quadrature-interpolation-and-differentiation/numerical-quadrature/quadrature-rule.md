# Quadrature rule

Let $a$ and $b$ be real numbers, with no condition relating them, and let $n \in \mathbb{N}$. An *$n$-node quadrature rule* on $[a, b]$ consists of $n$ nodes $x_0, \dots, x_{n-1}$, each in the closed interval $[a, b] = \{x \in \mathbb{R} : a \le x \le b\}$, and $n$ real coefficients $A_0, \dots, A_{n-1}$. Nothing else is required: a node may be the endpoint $a$ or $b$, nodes may repeat, and the coefficients may have any sign. The rule with $n = 0$ has no nodes and no coefficients, and when $a > b$ the interval $[a, b]$ is empty, so there is no rule with $n \ge 1$. A rule involves no weight: the same rule is used with every [weight function](weight-functions-and-exactness/weight-function.md) on $[a, b]$, and its [exactness](weight-functions-and-exactness/exactness-of-a-quadrature-rule.md) is defined for a rule together with a weight function.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.2, (6.7)–(6.9). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
