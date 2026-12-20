# Indirect inference consistency and asymptotic normality

Indirect inference matches an auxiliary estimate on observed data to its average over simulated paths. If the binding function is injective with full-rank derivative, the estimator is consistent and root-n normal with a variance inflated by the simulation factor.

**Setting.** A structural model generates data $y_1,\dots,y_T$ given $\theta\in\Theta\subset\mathbb R^p$ compact. An auxiliary estimator $\hat\beta_T\in\mathbb R^q$, $q\ge p$, maximizes a criterion $\psi_T(y,\beta)$ that converges under $\theta$ to $\psi_\infty(\theta,\beta)$ with unique maximizer $b(\theta)$, the binding function. For $s=1,\dots,S$ let $\tilde\beta^s_T(\theta)$ be the auxiliary estimator on a path simulated at $\theta$ with draws fixed across $\theta$, and let $\hat m_T(\theta)=\hat\beta_T-S^{-1}\sum_{s=1}^S\tilde\beta^s_T(\theta)$. The estimator minimizes $\hat m_T(\theta)'\hat W_T\hat m_T(\theta)$ with $\hat W_T\xrightarrow{p}W$ positive definite.

**Theorem (Gouriéroux, Monfort and Renault 1993).** Suppose $b$ is injective and continuously differentiable, $\theta_0$ is interior, $B=\partial b(\theta_0)/\partial\theta'$ has full column rank $p$, the simulated auxiliary estimates converge uniformly in $\theta$ to $b(\theta)$; each centered process $\sqrt T(\tilde\beta_T^s-b)$ is stochastically equicontinuous at $\theta_0$ (its oscillation from $\theta_0$ on every shrinking neighborhood is $o_p(1)$); and $\sqrt T(\hat\beta_T-b(\theta_0))$ and $\sqrt T(\tilde\beta^s_T(\theta_0)-b(\theta_0))$, $s=1,\dots,S$, are asymptotically independent $N(0,\Omega)$ (for instance, with no exogenous variables shared across paths). Then $\hat\theta_T\xrightarrow{p}\theta_0$ and

$$
\sqrt T(\hat\theta_T-\theta_0)\xrightarrow{d}N\Bigl(0,\bigl(1+\tfrac1S\bigr)(B'WB)^{-1}B'W\Omega WB(B'WB)^{-1}\Bigr).
$$

With $W=\Omega^{-1}$ the variance is $(1+1/S)(B'\Omega^{-1}B)^{-1}$, the smallest in this class.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)
- [Asymptotic normality of smooth extremum estimators](extremum-estimator-asymptotic-normality.md)

## Sources

- C. Gourieroux, A. Monfort, E. Renault (1993). [Indirect inference](https://doi.org/10.1002/jae.3950080507). *Journal of Applied Econometrics* 8, S85-S118.
