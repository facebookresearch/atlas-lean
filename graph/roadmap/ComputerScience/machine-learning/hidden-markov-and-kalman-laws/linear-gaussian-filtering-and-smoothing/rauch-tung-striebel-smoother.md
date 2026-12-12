# Rauch-Tung-Striebel smoother gives the exact smoothing distribution of a linear-Gaussian model

In a linear-Gaussian state-space model, the smoothed state law given all observations is Gaussian, with moments obtained by a backward recursion that starts from the final filtered moments and corrects earlier filter estimates with a smoother gain.

**Theorem (Rauch–Tung–Striebel smoother).** Let $x_0\sim N(m_0,P_0)$ and, for $k=0,\dots,N-1$, $x_{k+1}=F_kx_k+w_k$ and $y_{k+1}=H_{k+1}x_{k+1}+v_{k+1}$, with $w_k\sim N(0,Q_k)$, $v_{k+1}\sim N(0,R_{k+1})$, $R_{k+1}$ positive definite, and $x_0,w_0,\dots,w_{N-1},v_1,\dots,v_N$ independent. Let $(m_{k|k},P_{k|k})$ be the Kalman filter moments of $x_k$ given $y_1,\dots,y_k$ (with $m_{0|0}=m_0$, $P_{0|0}=P_0$) and $(m_{k+1|k},P_{k+1|k})$ the predicted moments, and assume $P_{k+1|k}$ is positive definite for $k=0,\dots,N-1$. Initialize $m_{N|N}$, $P_{N|N}$ at the filtered moments and, for $k=N-1,N-2,\dots,0$, set

$$
G_k=P_{k|k}F_k^\top P_{k+1|k}^{-1},\qquad m_{k|N}=m_{k|k}+G_k\,(m_{k+1|N}-m_{k+1|k}),\qquad P_{k|N}=P_{k|k}+G_k\,(P_{k+1|N}-P_{k+1|k})\,G_k^\top .
$$

Then the conditional law of $x_k$ given $y_1,\dots,y_N$ is $N(m_{k|N},P_{k|N})$ for every $k=0,\dots,N$.

## Expansion

By the Markov property, $x_k$ is conditionally independent of $y_{k+1},\dots,y_N$ given $x_{k+1}$ and $y_1,\dots,y_k$, so the smoothed law is the filtered law of $x_k$ conditioned on $x_{k+1}$, averaged over the smoothed law of $x_{k+1}$; Gaussian conditioning gives the gain $G_k$ and the two update formulas, and backward induction from $k=N$ finishes the proof. A good expansion adds pages for the backward conditional law $x_k\mid x_{k+1},y_{1:k}$, Gaussian averaging of a linear conditional mean, and the joint Gaussianity of states and observations.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman filter step](../../probabilistic-graphical-models/kalman-filter/step.md)
- [Equivalence of linear-Gaussian 4D-Var and the Kalman smoother](../../../../EarthScience/atmosphere-and-climate/climate-data-assimilation/linear-gaussian-4d-var-kalman-smoother-equivalence.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman filter step](../../probabilistic-graphical-models/kalman-filter/step.md)
- [The posterior covariance is positive semidefinite](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/pos-semidef-sub-mul-inv-mul.md)

## Sources

- H. E. Rauch, F. Tung, C. T. Striebel, *Maximum likelihood estimates of linear dynamic systems*, AIAA Journal 3(8):1445-1450, 1965. Fixed-interval smoothing equations (main result). <https://doi.org/10.2514/3.3166>
