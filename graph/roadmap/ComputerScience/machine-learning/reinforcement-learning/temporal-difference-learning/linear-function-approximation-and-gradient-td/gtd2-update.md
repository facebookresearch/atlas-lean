# GTD2 update

Given the linear TD samples, start with $\theta_0,w_0\in\mathbb R^n$. Let $\alpha_k$
and $\beta_k$ be positive step sizes. At each $k\ge 0$, GTD2 uses the current TD
error $\delta_k$ and the same current auxiliary vector $w_k$ in the pair of updates

$$
\begin{aligned}
\theta_{k+1}&=\theta_k+\alpha_k(\phi_k-\gamma\phi'_k)(\phi_k^\top w_k),\\
w_{k+1}&=w_k+\beta_k(\delta_k-\phi_k^\top w_k)\phi_k.
\end{aligned}
$$

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)

## Proof depends on

None.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §2 for the TD error; §4, (8) and (9).
