# g-supermartingale decomposition

Let $g$ be a driver as in the definition of the [g-expectation](g-expectation.md) that does not depend on $y$. A process $(Y_t)_{0 \le t \le T}$ with $E[\sup_{t \le T} Y_t^2] < \infty$ is a *g-supermartingale* (*g-martingale*) if $Y_s \ge \mathcal{E}_g[Y_t \mid \mathcal{F}_s]$ (respectively $=$) for all $s \le t$.

**Theorem.** Let $(Y_t)$ be a right-continuous g-supermartingale on $[0, T]$ with $E[\sup_{t \le T} Y_t^2] < \infty$. Then there is a unique pair $(M, A)$ with $M$ a g-martingale, $A$ an increasing càdlàg process with $A_0 = 0$, and $Y_t = M_t - A_t$ for all $t \in [0, T]$. Moreover, $Y$ is the unique solution of

$$
Y_t = Y_T + \int_t^T g(s, Z_s) \, ds + (A_T - A_t) - \int_t^T Z_s \, dB_s , \qquad t \in [0, T],
$$

for some progressive $Z$ with $E \int_0^T Z_s^2 \, ds < \infty$.

## Depends on

- [g-expectation](g-expectation.md): drivers, g-expectations and their conditional versions.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 2, Proposition 2.5, which the source takes from S. Peng (1999), “Monotonic limit theorem of BSDE and nonlinear decomposition theorem of Doob–Meyer's type”, *Probability Theory and Related Fields* 113, 473–499.
