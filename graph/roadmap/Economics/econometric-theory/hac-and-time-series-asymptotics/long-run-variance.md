# Long-run variance

**Stationary vector sequences.** Let $\{h_t\}_{t \in \mathbb{Z}}$ be a covariance-stationary sequence in $\mathbb{R}^k$ with mean zero and autocovariance matrices $\Gamma_j = \mathbb{E}[h_t h_{t-j}^\top]$, so that $\Gamma_{-j} = \Gamma_j^\top$. When $\sum_{j \in \mathbb{Z}} \lVert \Gamma_j \rVert \lt \infty$, the **long-run variance** of $\{h_t\}$ is the $k \times k$ matrix

$$
S = \sum_{j=-\infty}^{\infty} \Gamma_j = \Gamma_0 + \sum_{j=1}^{\infty} \left(\Gamma_j + \Gamma_j^\top\right).
$$

**Scalar sequences.** For a real sequence $\{u_t\}_{t \ge 1}$, not necessarily stationary, with mean zero, finite second moments and partial sums $S_n = \sum_{t=1}^n u_t$, the **long-run variance** of $\{u_t\}$ is

$$
\sigma^2 = \lim_{n \to \infty} \frac{1}{n}\mathbb{E}\big[S_n^2\big]
$$

whenever the limit exists.

## Depends on

None.

## Sources

- Whitney K. Newey and Kenneth D. West, "A Simple, Positive Semi-Definite, Heteroskedasticity and Autocorrelation Consistent Covariance Matrix", *Econometrica* 55(3):703–708, 1987, [doi:10.2307/1913610](https://doi.org/10.2307/1913610).
- P. C. B. Phillips, "Time Series Regression with a Unit Root", *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
