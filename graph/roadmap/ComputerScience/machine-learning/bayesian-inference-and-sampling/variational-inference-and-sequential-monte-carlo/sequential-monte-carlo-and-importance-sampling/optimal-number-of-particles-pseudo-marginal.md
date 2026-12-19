# Optimal number of particles in pseudo-marginal Metropolis-Hastings

For pseudo-marginal Metropolis-Hastings with Gaussian log-likelihood noise independent of the parameter, the integrated autocorrelation time has an explicit formula under the perfect proposal, and the relative computing time is minimized when the noise standard deviation is about 0.92; a robust choice across scenarios is about 1.2.

**Theorem (Doucet–Pitt–Deligiannidis–Kohn).** Consider pseudo-marginal Metropolis–Hastings targeting $\pi(\theta)$ with an unbiased likelihood estimator, and let $Z=\log\hat L(\theta)-\log L(\theta)$. Assume that the law of $Z$ does not depend on $\theta$ and is $N(-\sigma^2/2,\sigma^2)$, and consider the perfect proposal $q(\theta,\cdot)=\pi$. Then under stationarity the noise of the current state has law $\pi_z=N(\sigma^2/2,\sigma^2)$, the acceptance probability given current noise $z$ is

$$
\varrho_z(z)=1-\Phi\Bigl(\frac z\sigma+\frac\sigma2\Bigr)+e^{-z}\,\Phi\Bigl(\frac z\sigma-\frac\sigma2\Bigr),
$$

with $\Phi$ the standard normal distribution function, and for every $h\in L^2(\pi)$ with $\mathrm{Var}_\pi(h)>0$ the integrated autocorrelation time of $\theta$-averages is

$$
\mathrm{IF}(h,\sigma)=2\,E_{\pi_z}\bigl[1/\varrho_z(Z)\bigr]-1,
$$

independent of $h$. If $\sigma^2=\sigma_1^2/N$ and the cost per iteration is proportional to $N$, the relative computing time $\mathrm{RCT}(\sigma)=\mathrm{IF}(h,\sigma)/\sigma^2$ is minimized at $\sigma\approx0.92$, where it equals about $5.36$, and equals about $6.10$ at $\sigma=1.2$.

For an inefficient exact chain the source derives, from its Corollary 2, the lower bound $\mathrm{lRCT}_2(\sigma)=1/\{2\sigma^2\Phi(-\sigma/\sqrt2)\}$ on the relative computing time of an auxiliary chain whose acceptance factorizes into an exact and a noise part; this bound is attained as the exact chain's integrated autocorrelation time tends to infinity, is minimized at $\sigma\approx1.68$ (value about $1.51$) and equals about $1.75$ at $\sigma=1.2$. The recommendation $\sigma\approx1.2$ balances the two scenarios; it is not an exact minimizer for every observable and exact kernel.

## Expansion

Represent pseudo-marginal Metropolis–Hastings as a Metropolis–Hastings chain on $(\theta,Z)$ with target $\pi(\theta)e^{z}N(z;-\sigma^2/2,\sigma^2)$. Under the independence assumption, bound the asymptotic variance of the pseudo-marginal chain above and below in terms of that of the exact chain and of an explicit function of $\sigma$ obtained from a related independence sampler in $Z$. Minimize $\sigma^{-2}$ times these bounds numerically to obtain the optimal ranges.

## Depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Proof depends on

- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](../../monte-carlo-and-importance-sampling/pseudo-marginal-mh-exactness-with-unbiased-nonne.md)
- [Consistency of self-normalized importance sampling and the range of the effective sample size](../../monte-carlo-and-importance-sampling/self-normalized-importance-sampling-ratio-consis.md)

## Sources

- A. Doucet, M. K. Pitt, G. Deligiannidis and R. Kohn, *Efficient implementation of Markov chain Monte Carlo when using an unbiased likelihood estimator*, Biometrika 102(2) (2015), 295–313, <https://doi.org/10.1093/biomet/asu075>.
