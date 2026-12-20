# Consistency of extremum estimators under uniform convergence

An approximate maximizer of a sample criterion converges to the unique maximizer of the limit criterion when the parameter space is compact, the limit is continuous, and convergence is uniform. This is the basic consistency theorem behind maximum likelihood, nonlinear least squares and GMM.

**Setting.** Let $\hat\theta_n$ be an extremum estimator for a sample criterion $Q_n$ on $\Theta\subseteq\mathbb R^p$ with population criterion $Q_0$.

**Theorem (Newey and McFadden 1994).** Suppose

- $Q_0$ is uniquely maximized on $\Theta$ at $\theta_0$;
- $\Theta$ is compact;
- $Q_0$ is continuous on $\Theta$;
- $\sup_{\theta\in\Theta}|Q_n(\theta)-Q_0(\theta)|\xrightarrow{p}0$.

Then $\hat\theta_n\xrightarrow{p}\theta_0$.

**Remark.** Compactness can be dropped when $Q_n$ is concave for every $n$, $\theta_0$ lies in the interior of a convex $\Theta$, $Q_0$ is uniquely maximized at $\theta_0$, and $Q_n(\theta)\xrightarrow{p}Q_0(\theta)$ pointwise; concavity upgrades pointwise convergence to uniform convergence on compact neighborhoods of $\theta_0$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

None.

## Sources

- W. K. Newey, D. McFadden (1994). [Chapter 36 Large sample estimation and hypothesis testing](https://doi.org/10.1016/s1573-4412(05)80005-4). *Handbook of Econometrics*, 2111-2245.
