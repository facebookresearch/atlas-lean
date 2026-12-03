# Non-uniqueness of optimal martingale plans from an atomic law

Let $\mu = \frac12 (\delta_{-1} + \delta_1)$ and $\nu = \frac13 (\delta_{-2} + \delta_0 + \delta_2)$, and let $h : \mathbb R \to \mathbb R$ be even, for instance $h(z) = z^4$, $h(z) = |z|$ or $h(z) = -|z|$. Then the martingale transport plans from $\mu$ to $\nu$ form the segment

$$\pi_\lambda = \sum_{i,j} a_{ij}(\lambda)\, \delta_{(x_i, y_j)}, \qquad (a_{ij}(\lambda)) = \begin{pmatrix} 1/4 & 1/4 & 0 \\ 1/12 & 1/12 & 1/3 \end{pmatrix} + \lambda \begin{pmatrix} 1/12 & -1/6 & 1/12 \\ -1/12 & 1/6 & -1/12 \end{pmatrix}, \quad \lambda \in [0, 1],$$

with $(x_1, x_2) = (-1, 1)$ and $(y_1, y_2, y_3) = (-2, 0, 2)$, and all of them have the same cost $\frac{11}{12} h(1) + \frac{1}{12} h(3)$ for $c(x, y) = h(y - x)$. So every martingale transport plan is optimal, and the optimizer is not unique; for $h(z) = z^4$ the common cost is $23/3$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof

A martingale plan is a nonnegative $2 \times 3$ matrix $(a_{ij})$ with row sums $1/2$, column sums $1/3$, and row barycenters $x_i$: $2(a_{13} - a_{11}) = -1/2$ and $2(a_{23} - a_{21}) = 1/2$. With $s = a_{13}$ these give $a_{11} = 1/4 + s$, $a_{12} = 1/4 - 2s$, $a_{21} = 1/12 - s$, $a_{22} = 1/12 + 2s$, $a_{23} = 1/3 - s$, and the third column sum $a_{13} + a_{23} = 1/3$ holds automatically. Nonnegativity is equivalent to $0 \le s \le 1/12$, and $\lambda = 12 s$ gives the stated segment. The displacements $|y_j - x_i|$ are $3$ for the entries $(1, 3)$ and $(2, 1)$ and $1$ for the other four, so, $h$ being even, the cost is $h(1)(1 - a_{13} - a_{21}) + h(3)(a_{13} + a_{21})$ with $a_{13} + a_{21} = 1/12$ for every $s$. For $h(z) = z^4$ this is $\frac{11}{12} + \frac{81}{12} = \frac{23}{3}$.

The example shows that the hypothesis that $\mu$ has no atoms cannot be dropped from the uniqueness statements for the costs $-|y - x|$ and $|y - x|$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.3.1, and Remarks 7.6 and 7.7.
