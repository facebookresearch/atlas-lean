# Consistency of sieve extremum estimators

An approximate maximizer of a sample criterion over a growing sequence of compact sieves is consistent for a well-separated maximizer in an infinite-dimensional space, provided the sieves approximate the target and the criterion converges uniformly over them.

**Setting.** Let $(\mathcal A,d)$ be a metric parameter space, possibly infinite dimensional, with population criterion $Q:\mathcal A\to[-\infty,\infty)$ and sample criteria $\hat Q_n$. Let $\mathcal A_1\subseteq\mathcal A_2\subseteq\cdots\subseteq\mathcal A$ be sieves and $k(n)\to\infty$. An approximate sieve extremum estimator satisfies $\hat Q_n(\hat\alpha_n)\ge\sup_{\alpha\in\mathcal A_{k(n)}}\hat Q_n(\alpha)-O_p(\eta_n)$ with $\eta_n\to0$.

**Theorem (Gallant and Nychka 1987; Chen 2007).** Suppose

- $Q(\alpha_0)$ is finite and, for every $\epsilon>0$, $\sup\{Q(\alpha):\alpha\in\mathcal A,\ d(\alpha,\alpha_0)\ge\epsilon\}<Q(\alpha_0)$;
- there are $\pi_k\alpha_0\in\mathcal A_k$ with $d(\pi_k\alpha_0,\alpha_0)\to0$ and $Q(\pi_{k(n)}\alpha_0)\to Q(\alpha_0)$;
- each $\mathcal A_k$ is compact under $d$ and $Q$ is upper semicontinuous on $\mathcal A_k$;
- $\sup_{\alpha\in\mathcal A_{k(n)}}|\hat Q_n(\alpha)-Q(\alpha)|\xrightarrow{p}0$.

Then $d(\hat\alpha_n,\alpha_0)\xrightarrow{p}0$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)

## Sources

- A. R. Gallant, D. W. Nychka (1987). [Semi-Nonparametric Maximum Likelihood Estimation](https://doi.org/10.2307/1913241). *Econometrica* 55, 363.
- X. Chen (2007). [Chapter 76 Large Sample Sieve Estimation of Semi-Nonparametric Models](https://doi.org/10.1016/s1573-4412(07)06076-x). *Handbook of Econometrics*, 5549-5632.
