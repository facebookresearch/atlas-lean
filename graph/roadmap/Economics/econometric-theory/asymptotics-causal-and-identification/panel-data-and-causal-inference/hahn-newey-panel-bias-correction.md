# Hahn-Newey jackknife and analytical bias correction for nonlinear panels

Hahn and Newey showed that the fixed-effects maximum likelihood estimator in nonlinear panels has an order-one-over-T bias that shifts its large-N, large-T normal limit, and that a panel jackknife or an analytical correction removes the shift without inflating the variance.

**Setting.** Observations $z_{it}$, independent across $i$ and, given $\alpha_{i0}$, independent across $t$, with density $f(z\mid\theta_0,\alpha_{i0})$; $\theta\in\Theta\subset\mathbb{R}^p$ compact with $\theta_0$ interior. The fixed-effects MLE maximizes $\sum_{i,t}\log f(z_{it}\mid\theta,\alpha_i)$ over $(\theta,\alpha_1,\dots,\alpha_N)$. Under smoothness, moment and identification conditions, the large-$N$ limit $\theta_T$ of $\hat\theta$ for fixed $T$ satisfies $\theta_T=\theta_0+B/T+o(T^{-1})$; this expansion defines $B$. Let $\mathcal I$ be the positive definite information for $\theta$ after projecting out the incidental-parameter scores. Asymptotics take $N,T\to\infty$ with $N/T\to\kappa\in(0,\infty)$.

**Theorem (Hahn and Newey 2004).** With the sign convention above,

$$
\sqrt{NT}(\hat\theta-\theta_0)\xrightarrow{d}\mathcal N\big(\sqrt\kappa\,B,\ \mathcal I^{-1}\big).
$$

The panel jackknife $\tilde\theta=T\hat\theta-(T-1)T^{-1}\sum_{t=1}^T\hat\theta_{(t)}$, where $\hat\theta_{(t)}$ omits period $t$, and the analytical correction $\hat\theta-\hat B/T$ with a consistent plug-in $\hat B$, both satisfy $\sqrt{NT}(\cdot-\theta_0)\xrightarrow{d}\mathcal N(0,\mathcal I^{-1})$.

## Expansion

- Expand the concentrated score in $T^{-1}$ to obtain the bias term $B$ of the incidental-parameter problem.
- Derive the joint large-$N$, large-$T$ normal limit with mean $\sqrt\kappa B$.
- Show the leave-one-period-out combination cancels the $B/T$ term while preserving the variance.
- Show the plug-in estimator of $B$ is consistent, giving the analytical correction.

## Depends on

- [Extremum estimator](../extremum-gmm-and-empirical-likelihood/extremum-estimator.md)

## Proof depends on

- [Extremum estimator asymptotic normality](../extremum-gmm-and-empirical-likelihood/extremum-estimator-asymptotic-normality.md)

## Sources

- [J. Hahn and W. Newey, Jackknife and Analytical Bias Reduction for Nonlinear Panel Models, Econometrica 72 (2004), 1295-1319](https://doi.org/10.1111/j.1468-0262.2004.00533.x)
