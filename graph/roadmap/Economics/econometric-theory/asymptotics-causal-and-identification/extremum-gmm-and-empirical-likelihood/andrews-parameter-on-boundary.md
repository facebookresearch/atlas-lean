# Andrews asymptotic distribution when a parameter is on a boundary

When the true parameter lies on the boundary of the parameter space, the scaled extremum estimator converges to the projection of a Gaussian vector onto the local cone of the parameter space, and Wald, LR and score statistics have non-chi-square limits.

**Setting.** Let $\hat\theta_n$ maximize $Q_n$ over $\Theta\subseteq\mathbb R^p$ up to $o_p(n^{-1})$, with $\hat\theta_n\xrightarrow{p}\theta_0$. Assume the quadratic expansion

$$
Q_n(\theta)-Q_n(\theta_0)=\nabla Q_n(\theta_0)'(\theta-\theta_0)-\tfrac12(\theta-\theta_0)'J(\theta-\theta_0)+R_n(\theta),
$$

with $J$ positive definite, $\sqrt n\,\nabla Q_n(\theta_0)\xrightarrow{d}N(0,\Sigma)$, and $n|R_n(\theta)|\le o_p(1+n\|\theta-\theta_0\|^2)$ uniformly over $\|\theta-\theta_0\|\le\gamma_n$ for every $\gamma_n\to0$. Assume $\Theta-\theta_0$ is locally equal to a closed convex cone $\Lambda$: there is $\epsilon>0$ with $(\Theta-\theta_0)\cap B_\epsilon=\Lambda\cap B_\epsilon$, where $B_\epsilon$ is the closed ball of radius $\epsilon$ about $0$.

**Theorem (Andrews 1999).** Let $Z\sim N(0,J^{-1}\Sigma J^{-1})$. Then $\sqrt n(\hat\theta_n-\theta_0)=O_p(1)$ and

$$
\sqrt n(\hat\theta_n-\theta_0)\xrightarrow{d}\hat\lambda=\arg\min_{\lambda\in\Lambda}(\lambda-Z)'J(\lambda-Z).
$$

If $\Sigma=J$, the quasi-LR statistic $2n[Q_n(\hat\theta_n)-Q_n(\theta_0)]$ converges to $\hat\lambda'J\hat\lambda$. For interior $\theta_0$, $\Lambda=\mathbb R^p$ and $\hat\lambda=Z$; for $p=1$, $\Theta=[0,\infty)$, $\theta_0=0$, the limit is $\max(Z,0)$ and the LR limit is the equal mixture of $\chi^2_0$ and $\chi^2_1$.

## Expansion

- Show $\sqrt n$-consistency by comparing the criterion at $\hat\theta_n$ and $\theta_0$ through the quadratic expansion and positive definiteness of $J$.
- Rewrite the local criterion as $-\tfrac12(\lambda-Z_n)'J(\lambda-Z_n)$ plus terms free of $\lambda$, where $Z_n=J^{-1}\sqrt n\,\nabla Q_n(\theta_0)$.
- Use the local cone property to replace $\sqrt n(\Theta-\theta_0)$ by $\Lambda$ on shrinking neighborhoods.
- Apply the continuous mapping theorem to the $J$-projection onto the closed convex cone, which is unique and continuous.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)
- [Asymptotic normality of smooth extremum estimators](extremum-estimator-asymptotic-normality.md)

## Sources

- D. W. K. Andrews (1999). [Estimation When a Parameter is on a Boundary](https://doi.org/10.1111/1468-0262.00082). *Econometrica* 67, 1341-1383.
