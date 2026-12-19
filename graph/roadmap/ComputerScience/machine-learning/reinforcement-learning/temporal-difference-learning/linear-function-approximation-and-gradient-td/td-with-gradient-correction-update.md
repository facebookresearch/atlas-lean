# TD update with gradient correction

Given the linear TD samples, initial vectors $\theta_0,w_0\in\mathbb R^n$ and positive
step sizes $\alpha_k,\beta_k$, TD with gradient correction (TDC) uses, for $k\ge 0$,

$$
\begin{aligned}
\theta_{k+1}&=\theta_k+\alpha_k\delta_k\phi_k-\alpha_k\gamma\phi'_k(\phi_k^\top w_k),\\
w_{k+1}&=w_k+\beta_k(\delta_k-\phi_k^\top w_k)\phi_k.
\end{aligned}
$$

Both terms of the $\theta$ increment use the same step $\alpha_k$. The source prints
the step of the correction term in (10) without a subscript; its rewriting of (10)
just after (13) and equation (15) in §6 use $\alpha_k$.

## Depends on

- [Off-policy sampling for linear temporal-difference learning](off-policy-linear-td-sampling.md)

## Proof depends on

None.

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvári and E. Wiewiora, [*Fast Gradient-Descent Methods for Temporal-Difference Learning with Linear Function Approximation*](https://icml.cc/2009/papers/546.pdf), ICML 2009, conference PDF, §2 for the TD error; §4, (9) and (10); §6, rewriting of (10) after (13) and the correction term in (15).
