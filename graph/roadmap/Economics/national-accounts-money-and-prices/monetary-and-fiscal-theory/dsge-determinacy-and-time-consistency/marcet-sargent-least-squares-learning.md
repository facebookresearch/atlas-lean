# Marcet-Sargent convergence of least-squares learning

In self-referential linear stochastic models, recursive least-squares learning that is kept in a compact part of the right domain of attraction converges almost surely to a rational expectations equilibrium that is a locally stable rest point of the associated differential equation, provided that the resets that keep it there are finitely many, or lead only to points whose trajectories stay a common distance away from the boundary of that part. It converges with probability zero to a linearly unstable one if the noise is nondegenerate in the unstable directions in a suitable sense; the eigenvalue test alone does not show this.

**Setting.** Agents' perceived law is $y_t=\beta^{\top}w_{t-1}+\text{error}$ with regressors $w_t\in\mathbb{R}^d$; when beliefs are $\beta$, the actual law is $y_t=T(\beta)^{\top}w_{t-1}+u_t$. Here the noise $u_t$ has conditional mean zero given all past regressors, beliefs, second-moment estimates and observations, the second moments of $w_{t-1}u_t^{\top}$ are uniformly bounded, and $T$ is $C^1$ on an open set $D$ on which the state process is stationary with second-moment matrix $M(\beta)$ positive definite. Beliefs update by recursive least squares with a projection facility keeping $\beta_t$ in a compact $\bar D\subset D$: for $t\ge1$, with a positive definite $R_0$,

$$
\beta_t=\beta_{t-1}+\frac{1}{t+1}R_t^{-1}w_{t-1}\left(y_t-\beta_{t-1}^{\top}w_{t-1}\right)^{\top},\qquad R_t=R_{t-1}+\frac{1}{t+1}\left(w_{t-1}w_{t-1}^{\top}-R_{t-1}\right).
$$

So every $R_t$ is positive definite. (With the gain $1/t$, $R_1=w_0w_0^{\top}$ would be singular for $d>1$; one can use it after a start from a sample of full rank.)

A rational expectations equilibrium is a fixed point $\beta_f=T(\beta_f)$.

**Theorem (Marcet and Sargent 1989).** Under the regularity conditions above (the conditions on the noise, bounded moments, Lipschitz dependence of the state on beliefs, averages of $w_tw_t^{\top}$ along slowly changing beliefs that converge to $M(\beta)$, and the projection facility), and if between two resets by this facility the pair $(\beta_t,R_t)$ follows the differential equation in 1 on bounded intervals of its time, with an error that tends to $0$ almost surely:

1. Consider the system

    $$
    \dot\beta=R^{-1}M(\beta)\,(T(\beta)-\beta),\qquad\dot R=M(\beta)-R .
    $$

    If all eigenvalues of $DT(\beta_f)$ have real part less than $1$, then $(\beta_f,M(\beta_f))$ is a locally asymptotically stable rest point of it. It can be one also when some of them have real part $1$, but then this has to be shown separately. Suppose that it is one. Let $Z$ be a compact part of its domain of attraction that contains it in the interior, and let the projection facility keep $(\beta_t,R_t)$ in $Z$ by resets. Suppose that almost surely there are only finitely many resets; or that a reset is made only when the update would leave $Z$, and leads to a point whose whole forward trajectory stays at least a distance $\delta>0$ away from the boundary of $Z$, with the same $\delta$ for all resets; one fixed reset point with this property will do. Then $\beta_t\to\beta_f$ almost surely. It is not enough that each of these trajectories stays in the interior of $Z$: if the points come closer and closer to the boundary, the resets can go on for ever, and $\beta_t$ can converge to another point.
2. An eigenvalue of $DT(\beta_f)$ with real part greater than $1$ makes $\beta_f$ linearly unstable for the limiting belief dynamics. Almost-sure nonconvergence of the stochastic recursion needs an additional nondegenerate noise-excitation hypothesis in the unstable directions; it does not follow from the eigenvalue test alone. For $d=1$, $w_t=1$, no noise and $T(\beta)=2\beta$, beliefs that start at the unstable fixed point $0$ stay there.

**Remark.** Near $\beta_f$ the test is the same as for the simpler equation $\dot\beta=T(\beta)-\beta$, because $T(\beta_f)=\beta_f$ makes the factor $R^{-1}M(\beta)$ drop out of the linearization. The domains of attraction of the two systems differ in general.

## Expansion

- Cast the pair $(\beta_t,R_t)$ as a stochastic approximation with decreasing gain $1/(t+1)$. The conditional mean of the noise matters here: for $d=1$, $w_t=1$, $T=0$ and one fair sign $u_t=u$ for all $t$, beliefs converge to $u$ and not to the fixed point $0$.
- Average the update at fixed beliefs to get the mean field $R^{-1}M(\beta)(T(\beta)-\beta)$ and the ODE whose rest points are equilibria with $R=M(\beta)$. If $M$ is differentiable at $\beta_f$, the linearization of this ODE at $(\beta_f,M(\beta_f))$ is block triangular with the diagonal blocks $DT(\beta_f)-I$ and $-I$, where $I$ is the identity, so its eigenvalues are those of $DT(\beta_f)-I$ and $-1$. Lipschitz dependence of the state on beliefs does not make $M$ differentiable: for $d=1$, $w_t=1+|\beta_t|$, $T=0$ and no noise, $M(\beta)=(1+|\beta|)^2$ has a kink at $\beta_f=0$. The belief equation still has the linear part $(DT(\beta_f)-I)(\beta-\beta_f)$, with a remainder $o(\|\beta-\beta_f\|)$ as $(\beta,R)\to(\beta_f,M(\beta_f))$. This is enough if all eigenvalues of $DT(\beta_f)$ have real part less than $1$: near the rest point the beliefs converge exponentially, and $R$ follows, because solutions of $\dot R=M(\beta)-R$ forget their initial value exponentially fast.
- Apply Ljung's ODE theorem for convergence to locally stable rest points and nonconvergence results for unstable ones. For resets with a common distance $\delta$, use that all trajectories from the compact $Z$ enter a small neighbourhood of the rest point within one bounded time. Once the tracking error is small compared with $\delta$, the beliefs after a reset enter this neighbourhood without another exit and then stay near the rest point, so there are only finitely many resets.

## Depends on

None.

## Proof depends on

None.

## Sources

- Albert Marcet and Thomas J. Sargent, Convergence of least squares learning mechanisms in self-referential linear stochastic models, Journal of Economic Theory 48(2), 337-368, 1989: [doi:10.1016/0022-0531(89)90032-x](https://doi.org/10.1016/0022-0531(89)90032-x)
