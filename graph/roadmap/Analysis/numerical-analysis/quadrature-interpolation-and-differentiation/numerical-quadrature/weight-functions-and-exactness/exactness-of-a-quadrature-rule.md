# Exactness of a quadrature rule

Let $a < b$ be real numbers, let $w$ be a [weight function](weight-function.md) on $[a, b]$, let $m, n \in \mathbb{N}$, and let $Q$ be an $n$-node [quadrature rule](../quadrature-rule.md) on $[a, b]$ with nodes $x_0, \dots, x_{n-1}$ and coefficients $A_0, \dots, A_{n-1}$. The rule $Q$ is *exact through degree $m$* for $w$ if

$$\sum_{i=0}^{n-1} A_i\, p(x_i) = \int_{(a, b)} p(x)\, w(x)\, dx$$

for every real polynomial $p$ of degree at most $m$, the zero polynomial included. The left side is $0$ when $n = 0$. The right side is the Lebesgue integral over the open interval, which exists for every polynomial $p$ ([Integrable eval mul weight](../integrable-eval-mul-weight.md)). The reduction to the monomials $x^k$ with $0 \le k \le m$ is [Exact Up To iff moments](../exact-up-to-iff-moments.md).

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.4.1, item 3 and Example 6.4, and Section 6.6, (6.27). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
