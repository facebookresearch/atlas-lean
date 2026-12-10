# Kaplan–Yorke (Lyapunov) dimension

Given a finite nonincreasing real tuple $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_d$ ($d \ge 1$), the **Kaplan–Yorke (Lyapunov) dimension** $D_{\mathrm{KY}}(\lambda_1, \dots, \lambda_d) \in [0, d]$ interpolates the integer index where the cumulative sum of the largest Lyapunov exponents first turns negative.

## Definition

Let $d \ge 1$ and let $\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_d$ be real numbers. Define the partial sums $S_k = \sum_{i=1}^k \lambda_i$ for $1 \le k \le d$ (with $S_0 = 0$). The **Kaplan–Yorke dimension** $D_{\mathrm{KY}}(\lambda_1, \dots, \lambda_d) \in [0, d]$ is defined piecewise by:

1. If $\lambda_1 < 0$, then $D_{\mathrm{KY}} = 0$.
2. If $S_d = \sum_{i=1}^d \lambda_i \ge 0$, then $D_{\mathrm{KY}} = d$.
3. Otherwise ($\lambda_1 \ge 0$ and $S_d < 0$), let $j = \max\{k \in \{1, \dots, d - 1\} : S_k \ge 0\}$; then $j \ge 1$, $\lambda_{j+1} < 0$, and $S_j + \lambda_{j+1} = S_{j+1} < 0$, so $0 \le S_j / |\lambda_{j+1}| < 1$, and

    $$
    D_{\mathrm{KY}}(\lambda_1, \dots, \lambda_d) = j + \frac{\sum_{i=1}^j \lambda_i}{|\lambda_{j+1}|} \in [j, j + 1).
    $$

For an ergodic invariant measure $\mu$ of a $C^1$ diffeomorphism on a compact $d$-dimensional manifold with Lyapunov spectrum $\lambda_1 \ge \cdots \ge \lambda_d$, write $D_{\mathrm{KY}}(\mu) = D_{\mathrm{KY}}(\lambda_1, \dots, \lambda_d)$. In dimension $d = 2$ with $\lambda_1 > 0 > \lambda_2$ and $\lambda_1 + \lambda_2 < 0$, this reduces to $D_{\mathrm{KY}} = 1 + \lambda_1 / |\lambda_2|$.

## Depends on

- [Lyapunov spectrum of a smooth dynamical system](lyapunov-spectrum-of-a-smooth-dynamical-system.md)

## Proof depends on

None.

## Sources

- J. L. Kaplan and J. A. Yorke, ["Chaotic behavior of multidimensional difference equations"](https://doi.org/10.1007/BFb0064319), in *Functional Differential Equations and Approximation of Fixed Points*, Lecture Notes in Mathematics 730, Springer, 1979, pp. 204–227.
- P. Frederickson, J. L. Kaplan, E. D. Yorke, and J. A. Yorke, ["The Liapunov dimension of strange attractors"](https://doi.org/10.1016/0022-0396(83)90011-6), *Journal of Differential Equations* 49 (1983), no. 2, 185–207, Section 2.
