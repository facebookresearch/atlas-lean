# Kailath innovations theorem: the innovations of a linear filter form a white process

Subtracting from each observation its best affine prediction from the past produces uncorrelated innovations whose covariance is the noise covariance plus the prediction-error covariance; in jointly Gaussian continuous-time models the innovation process is a Brownian motion.

**Theorem (innovations).** (1) Discrete time. Let $y_k=z_k+v_k$ for $k\ge1$, where all variables have finite second moments, $v_k$ are centered and uncorrelated with covariance $R_k$ positive definite, and $v_k$ is uncorrelated with $z_j$ for $j\le k$ and with $v_j$ for $j<k$. Let $\hat z_{k|k-1}$ be the best affine predictor of $z_k$ from $y_1,\dots,y_{k-1}$ in mean square (with $\hat z_{1|0}=\mathbb Ez_1$) and $\nu_k=y_k-\hat z_{k|k-1}$. Then the innovations $\nu_k$ are centered and pairwise uncorrelated,

$$
\mathbb E[\nu_k\nu_k^\top]=R_k+\mathbb E\big[(z_k-\hat z_{k|k-1})(z_k-\hat z_{k|k-1})^\top\big],
$$

and $(1,\nu_1,\dots,\nu_k)$ span the same linear space as $(1,y_1,\dots,y_k)$. (2) Continuous time. Let $dy_t=z_t\,dt+dv_t$ on $[0,T]$ with $y_0=0$, where $(z_t)$ and the Brownian motion $v$ (with intensity matrix $R$ positive definite) are jointly Gaussian, $z$ is measurable with $\int_0^T\mathbb E|z_t|^2dt<\infty$, and the future increments of $v$ are independent of $\{z_s\}_{s\le t}$ and $\{v_s\}_{s\le t}$. Let $\hat z_t=\mathbb E[z_t\mid\mathcal Y_t]$, which in this jointly Gaussian case is an affine function of the past observations. Then $\nu_t=y_t-\int_0^t\hat z_s\,ds$ is a Brownian motion with intensity $R$ with respect to the observation filtration.

## Expansion

In discrete time $\nu_k$ is the residual of an orthogonal projection, hence orthogonal to the past span, which contains all earlier innovations; the span equality follows by induction, and the covariance formula follows from orthogonality of $v_k$ and the prediction error. In continuous time $\nu$ is a continuous martingale for the observation filtration with quadratic variation $Rt$, because the prediction term has finite variation, so Lévy's characterization applies; joint Gaussianity makes the conditional mean affine. Without Gaussianity the affine predictor and the conditional mean may differ, and in general only the conditional-mean innovation is a Brownian motion. A good expansion adds pages for affine least-squares prediction, Gram–Schmidt orthogonalization of an observation sequence, and Lévy's characterization.

## Depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman filter linear MMSE optimality without Gaussianity](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-filter-linear-mmse-optimality.md)

## Proof depends on

- [The Kalman filter gives the conditional law given the whole observation history](../../probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Kalman filter linear MMSE optimality without Gaussianity](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-filter-linear-mmse-optimality.md)

## Sources

- T. Kailath, *An innovations approach to least-squares estimation - Part I: Linear filtering in additive white noise*, IEEE Transactions on Automatic Control 13(6):646-655, 1968. Sections II-III (the innovation process theorem). <https://doi.org/10.1109/TAC.1968.1099025>
