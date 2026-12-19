# Ocone-Pardoux: asymptotic stability of the optimal filter with respect to its initial condition

For a stabilizable and detectable time-invariant linear model, the Kalman–Bucy filter started from a wrong Gaussian prior merges with the correctly initialized filter as time grows.

**Theorem (Ocone–Pardoux, linear case).** Consider $dX_t=AX_t\,dt+B\,dW_t$, $dY_t=CX_t\,dt+dV_t$ with constant matrices, independent standard Brownian motions $W,V$, and $X_0\sim N(m_0,P_0)$ independent of $(W,V)$. Assume $(A,B)$ is stabilizable and $(A,C)$ is detectable. Let $(m_t,P_t)$ be the Kalman–Bucy filter started from $(m_0,P_0)$ and $(\tilde m_t,\tilde P_t)$ the one started from $(\tilde m_0,\tilde P_0)$, with $P_0,\tilde P_0$ symmetric positive semidefinite, both driven by the same observations. Then $P_t$ and $\tilde P_t$ converge to the unique stabilizing solution $P_\infty$ of the algebraic Riccati equation $AP+PA^\top+BB^\top-PC^\top CP=0$, and

$$
\|P_t-\tilde P_t\|\to0,\qquad m_t-\tilde m_t\to0\quad\text{almost surely and in mean square as }t\to\infty,
$$

under the true law of $(X,Y)$. Hence the conditional laws $N(m_t,P_t)$ and $N(\tilde m_t,\tilde P_t)$ merge in the quadratic Wasserstein distance (in particular weakly); total variation merging need not hold, since two degenerate laws with different means stay at total variation distance $1$ while their means converge.

## Expansion

Under stabilizability and detectability, every positive semidefinite solution of the Riccati differential equation converges to the stabilizing solution $P_\infty$, for which $A-P_\infty C^\top C$ is Hurwitz; the difference of the means solves a linear equation whose homogeneous part is asymptotically $\dot e=(A-P_tC^\top C)e$ and whose forcing involves $(P_t-\tilde P_t)$ times the innovation, both of which decay. The nonlinear extensions in the cited paper rest on additional hypotheses and are not stated here. A good expansion adds pages for stabilizability and detectability, convergence of the Riccati differential equation and the mean-difference equation.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman–LQR duality and steady-state Riccati convergence](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-lqr-duality-and-steady-state-riccati-convergence.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman–LQR duality and steady-state Riccati convergence](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-lqr-duality-and-steady-state-riccati-convergence.md)
- [Kalman-Bucy filter and its Riccati differential equation](kalman-bucy-filter-and-riccati-equation.md)

## Sources

- D. Ocone, E. Pardoux, *Asymptotic stability of the optimal filter with respect to its initial condition*, SIAM Journal on Control and Optimization 34(1):226-243, 1996. The linear-Gaussian (Kalman-Bucy) stability result.
- R. van Handel, *The stability of conditional Markov processes and Markov chains in random environments*, The Annals of Probability 37(5):1876-1925, 2009. Section 1 (survey of filter stability results, including the linear-Gaussian case). <https://doi.org/10.1214/08-AOP448>
