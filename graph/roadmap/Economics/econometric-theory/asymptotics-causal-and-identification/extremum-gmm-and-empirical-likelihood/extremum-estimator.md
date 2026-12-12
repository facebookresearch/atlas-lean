# Extremum estimator and its population criterion

An extremum estimator approximately maximizes a data-dependent criterion over a parameter space; its large-sample behavior is governed by the limiting population criterion. Maximum likelihood, nonlinear least squares, M-estimators and minimum-distance (GMM) estimators are all members of this class.

**Setting.** Let $(\Omega,\mathcal F,P)$ be a probability space, let $\Theta\subseteq\mathbb R^p$ be a nonempty parameter set, and for each $n\ge1$ let $Q_n:\Omega\times\Theta\to\mathbb R$ be a sample criterion such that $Q_n(\cdot,\theta)$ is measurable for every $\theta$ and $\sup_{\theta\in\Theta}Q_n(\theta)<\infty$ almost surely. The dependence on $\omega$ is suppressed.

**Definition (Extremum estimator).** A sequence of $\Theta$-valued random vectors $\hat\theta_n$ is an extremum estimator for $Q_n$ if

$$
Q_n(\hat\theta_n)\ \ge\ \sup_{\theta\in\Theta}Q_n(\theta)-o_p(1).
$$

A deterministic function $Q_0:\Theta\to\mathbb R$ is the population criterion of $Q_n$ if $Q_n(\theta)\xrightarrow{p}Q_0(\theta)$ for every $\theta\in\Theta$, and $\theta_0\in\Theta$ is identified by $Q_0$ if it is the unique maximizer of $Q_0$ on $\Theta$.

**Examples.**

- M-estimators: $Q_n(\theta)=n^{-1}\sum_{i=1}^n m(Z_i,\theta)$ with $Z_i$ i.i.d. and $Q_0(\theta)=E[m(Z,\theta)]$ whenever finite; $m=\log f$ gives maximum likelihood.
- Minimum distance and GMM: $Q_n(\theta)=-\hat g_n(\theta)'\hat W_n\hat g_n(\theta)$ with $\hat g_n(\theta)=n^{-1}\sum_{i=1}^n g(Z_i,\theta)$ and positive semidefinite $\hat W_n\xrightarrow{p}W$, so $Q_0(\theta)=-g_0(\theta)'Wg_0(\theta)$ with $g_0(\theta)=E[g(Z,\theta)]$.

**Conventions.** Minimizing a criterion $R_n$ is covered by taking $Q_n=-R_n$. Stronger versions require the slack $o_p(n^{-1})$ in place of $o_p(1)$; measurability of $\hat\theta_n$ is assumed, or probabilities are read as outer probabilities.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. K. Newey, D. McFadden (1994). [Chapter 36 Large sample estimation and hypothesis testing](https://doi.org/10.1016/s1573-4412(05)80005-4). *Handbook of Econometrics*, 2111-2245.
