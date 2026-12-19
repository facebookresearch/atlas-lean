# Asymptotic normality of smooth extremum estimators

A consistent extremum estimator of an interior parameter is asymptotically normal with sandwich variance when the criterion is twice differentiable, its scaled gradient obeys a central limit theorem, and its Hessian converges uniformly to a nonsingular limit.

**Setting.** Let $\hat\theta_n$ be an extremum estimator for $Q_n$ on $\Theta\subseteq\mathbb R^p$ with $\hat\theta_n\xrightarrow{p}\theta_0$ and $\sqrt n\,\nabla_\theta Q_n(\hat\theta_n)\xrightarrow{p}0$ (this holds when $\hat\theta_n$ is an exact interior maximizer with probability tending to one).

**Theorem (Newey and McFadden 1994).** Suppose

- $\theta_0$ is in the interior of $\Theta$;
- with probability tending to one, $Q_n$ is twice continuously differentiable on a neighborhood $\mathcal N$ of $\theta_0$;
- $\sqrt n\,\nabla_\theta Q_n(\theta_0)\xrightarrow{d}N(0,\Sigma)$;
- there is $H(\theta)$, continuous at $\theta_0$, with $\sup_{\theta\in\mathcal N}\|\nabla^2_{\theta\theta}Q_n(\theta)-H(\theta)\|\xrightarrow{p}0$;
- $H=H(\theta_0)$ is nonsingular.

Then

$$
\sqrt n(\hat\theta_n-\theta_0)\xrightarrow{d}N\bigl(0,H^{-1}\Sigma H^{-1}\bigr).
$$

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)

## Sources

- W. K. Newey, D. McFadden (1994). [Chapter 36 Large sample estimation and hypothesis testing](https://doi.org/10.1016/s1573-4412(05)80005-4). *Handbook of Econometrics*, 2111-2245.
