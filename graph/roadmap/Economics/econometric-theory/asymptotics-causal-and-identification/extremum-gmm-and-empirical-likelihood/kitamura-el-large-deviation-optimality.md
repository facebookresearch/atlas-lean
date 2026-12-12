# Kitamura large-deviation optimality of empirical likelihood tests

Among tests of moment restrictions whose type-I error decays exponentially at a prescribed rate, the empirical likelihood ratio test achieves the fastest exponential decay of type-II error against every fixed alternative, a large-deviation Neyman–Pearson optimality.

**Setting.** Let $Z_1,\dots,Z_n$ be i.i.d. with law $\mu$ on $\mathbb R^d$, and $g:\mathbb R^d\times\Theta\to\mathbb R^m$ with $\Theta$ compact and $g$ continuous in $\theta$. The null is $\mu\in\mathcal P=\bigcup_{\theta\in\Theta}\{P:E_P[g(Z,\theta)]=0\}$. With empirical measure $\mu_n$ and $K(Q,P)=\int\log(dQ/dP)\,dQ$, the empirical likelihood statistic is $\mathrm{EL}_n=\inf_{\theta\in\Theta}\inf\{K(\mu_n,P):P\ll\mu_n,\ E_P[g(Z,\theta)]=0\}$, which equals $-n^{-1}$ times the log empirical likelihood ratio. Tests are rejection regions $\Omega_n$ defined through $\mu_n$, compared after the standard $\delta$-smoothing of regions in the Lévy metric.

**Theorem (failure of unrestricted exponential size control).** For the unrestricted scalar mean-zero null $\mathcal P=\{P:E_P[Z]=0,\ E_P|Z|<\infty\}$ and $g(z)=z$, the empirical likelihood test $\Omega_n^{\mathrm{EL}}=\{\mathrm{EL}_n\ge\eta\}$ has $\limsup_n n^{-1}\log\sup_{P\in\mathcal P}P^n(\Omega_n^{\mathrm{EL}})=0$ for every $\eta>0$. Indeed, $P_n=(1-1/n)\delta_1+(1/n)\delta_{-(n-1)}$ belongs to the null, and with probability $(1-1/n)^n$ the sample consists entirely of ones, so no empirical reweighting has mean zero. A generalized Neyman–Pearson optimality statement needs additional restrictions on the distribution class; see [Kitamura, Santos and Shaikh (2012)](https://doi.org/10.3982/ECTA8773), Theorem 3.1.

## Expansion

- Express rejection probabilities as large-deviation probabilities of the empirical measure and apply Sanov's theorem.
- Show by convex duality that $\mathrm{EL}_n$ is the Kullback–Leibler projection of $\mu_n$ onto the null, so its acceptance region is the largest region meeting the type-I rate.
- Use continuity of the projection in the Lévy metric, via the $\delta$-smoothing, to pass between open and closed sets in Sanov's bounds.
- Compare type-II exponents through the inclusion of any admissible acceptance region in the empirical likelihood acceptance region.

## Depends on

- [Generalized empirical likelihood (GEL) estimator](generalized-empirical-likelihood-estimator.md)

## Proof depends on

- [Owen empirical likelihood Wilks theorem](owen-empirical-likelihood-wilks.md)

## Sources

- Y. Kitamura (2001). [Asymptotic Optimality of Empirical Likelihood for Testing Moment Restrictions](https://doi.org/10.1111/1468-0262.00261). *Econometrica* 69, 1661-1672.
