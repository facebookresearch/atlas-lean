# Marcet-Sargent convergence of least-squares learning

In self-referential linear stochastic models, recursive least-squares learning converges almost surely to a rational expectations equilibrium that is a locally stable rest point of the associated differential equation, and converges with probability zero to an unstable one.

**Setting.** Agents' perceived law is $y_t=\beta^{\top}w_{t-1}+\text{error}$ with regressors $w_t\in\mathbb{R}^d$; when beliefs are $\beta$, the actual law is $y_t=T(\beta)^{\top}w_{t-1}+u_t$, where $T$ is $C^1$ on an open set $D$ on which the state process is stationary with second-moment matrix $M(\beta)$ positive definite. Beliefs update by recursive least squares with a projection facility keeping $\beta_t$ in a compact $\bar D\subset D$:

$$
\beta_t=\beta_{t-1}+\frac{1}{t}R_t^{-1}w_{t-1}\left(y_t-\beta_{t-1}^{\top}w_{t-1}\right)^{\top},\qquad R_t=R_{t-1}+\frac{1}{t}\left(w_{t-1}w_{t-1}^{\top}-R_{t-1}\right).
$$

A rational expectations equilibrium is a fixed point $\beta_f=T(\beta_f)$.

**Theorem (Marcet and Sargent 1989).** Under the regularity conditions above (bounded moments, Lipschitz dependence of the state on beliefs, and the projection facility):

1. If $\beta_f$ is a locally asymptotically stable rest point of $\dot\beta=T(\beta)-\beta$ and $\bar D$ lies in its domain of attraction, with the facility rarely binding, then $\beta_t\to\beta_f$ almost surely.
2. An eigenvalue of $DT(\beta_f)$ with real part greater than $1$ makes $\beta_f$ linearly unstable for the limiting belief dynamics. Almost-sure nonconvergence of the stochastic recursion needs an additional nondegenerate noise-excitation hypothesis in the unstable directions; it does not follow from the eigenvalue test alone.

## Expansion

- Cast the pair $(\beta_t,R_t)$ as a stochastic approximation with decreasing gain $1/t$.
- Average the update at fixed beliefs to get the mean field $R^{-1}M(\beta)(T(\beta)-\beta)$ and the ODE whose rest points are equilibria with $R=M(\beta)$.
- Apply Ljung's ODE theorem for convergence to locally stable rest points and nonconvergence results for unstable ones.

## Depends on

None.

## Proof depends on

None.

## Sources

- Albert Marcet and Thomas J. Sargent, Convergence of least squares learning mechanisms in self-referential linear stochastic models, Journal of Economic Theory 48(2), 337-368, 1989: [doi:10.1016/0022-0531(89)90032-x](https://doi.org/10.1016/0022-0531(89)90032-x)
