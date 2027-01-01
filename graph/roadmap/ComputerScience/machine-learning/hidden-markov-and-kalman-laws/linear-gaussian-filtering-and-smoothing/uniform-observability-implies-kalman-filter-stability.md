# Uniform complete observability and controllability imply exponential stability of the Kalman filter

For time-varying linear systems that are uniformly completely observable and controllable, the Kalman filter covariance stays uniformly bounded above and below and the filter's error dynamics are uniformly exponentially stable after an initial window.

**Theorem (Deyst–Price stability).** Consider $x_{k+1}=F_kx_k+G_kw_k$, $y_k=H_kx_k+v_k$ for $k\ge0$, where $x_0$ has finite covariance $P_0$ and is uncorrelated with the noises, and $w_k,v_k$ are mutually uncorrelated white noises with covariances $Q_k$ and $R_k$. Assume $F_k$ invertible and that $F_k,F_k^{-1},G_k,H_k,Q_k,R_k,R_k^{-1}$ are uniformly bounded. Let $\Phi(k,i)=F_{k-1}\cdots F_i$ for $i\le k$ (with $\Phi(k,k)=I$) and $\Phi(i,k)=\Phi(k,i)^{-1}$. Assume uniform complete observability and controllability: there are $N\ge1$ and $0<\alpha\le\beta$ with

$$
\alpha I\le\sum_{i=k-N}^{k}\Phi(i,k)^\top H_i^\top R_i^{-1}H_i\Phi(i,k)\le\beta I,\qquad \alpha I\le\sum_{i=k-N}^{k-1}\Phi(k,i+1)G_iQ_iG_i^\top\Phi(k,i+1)^\top\le\beta I
$$

for all $k\ge N$. Then the Kalman filter error covariances satisfy $c_1I\le P_{k|k}\le c_2I$ for all $k\ge N$, with $0<c_1\le c_2$ depending only on $N,\alpha,\beta$ and the uniform bounds (not on $P_0$), and the homogeneous error recursion $e_{k+1}=(I-K_{k+1}H_{k+1})F_ke_k$ is uniformly exponentially stable on $k\ge N$: there are $c>0$ and $\lambda\in(0,1)$ with $\|e_k\|\le c\,\lambda^{k-j}\|e_j\|$ for all $k\ge j\ge N$.

## Expansion

The bounds on $P_{k|k}$ come from comparing the filter with suboptimal estimators built from observations $k-N$ through $k$ inclusive and from the information form of the covariance recursion. Then $V_k(e)=e^\top P_{k|k}^{-1}e$ is a Lyapunov function that decreases by a uniform factor over every window of $N$ steps. A good expansion adds pages for the observability and controllability Gramians, the two covariance bounds, and the Lyapunov argument for exponential stability.

## Depends on

- [Kalman filter step](../../probabilistic-graphical-models/kalman-filter/step.md)
- [Kalman rank condition](../../../../Analysis/control-theory/controllability-of-linear-systems/is-controllable-on-iff-kalman.md)
- [Kalman–LQR duality and steady-state Riccati convergence](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-lqr-duality-and-steady-state-riccati-convergence.md)

## Proof depends on

- [Kalman filter step](../../probabilistic-graphical-models/kalman-filter/step.md)
- [Kalman rank condition](../../../../Analysis/control-theory/controllability-of-linear-systems/is-controllable-on-iff-kalman.md)
- [Kalman–LQR duality and steady-state Riccati convergence](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-lqr-duality-and-steady-state-riccati-convergence.md)

## Sources

- J. J. Deyst, C. F. Price, *Conditions for asymptotic stability of the discrete minimum-variance linear estimator*, IEEE Transactions on Automatic Control 13(6):702-705, 1968. Main theorem. <https://doi.org/10.1109/TAC.1968.1099024>
