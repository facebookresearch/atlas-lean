# Wasserstein approximate Bayesian computation

Approximate Bayesian computation that compares empirical distributions of observed and simulated data by a Wasserstein distance needs no summary statistics, recovers the posterior at zero tolerance and concentrates on Wasserstein-minimizing parameters as data grow.

**Theorem (Bernton–Jacob–Gerber–Robert).** Let observations take values in $\mathcal{Y}=\mathbb{R}^{d_y}$ with the Euclidean metric, let $y_{1:n}$ be data with empirical measure $\hat\mu_n$, generated from $\mu_\star$, let $\{\mu^{(n)}_\theta:\theta\in\mathcal{H}\}$ be a model for $n$ observations with marginal $\mu_\theta$, prior $\pi$, and synthetic-data empirical measure $\hat\mu_{\theta,n}$, and let the WABC posterior with threshold $\varepsilon$ be the law of $\theta$ given $W_p(\hat\mu_n,\hat\mu_{\theta,n})\le\varepsilon$.

1. (Small threshold, fixed $n$) Suppose $\mu^{(n)}_\theta$ has a density $f^{(n)}_\theta$ with respect to Lebesgue measure on $\mathcal{Y}^n$, continuous and exchangeable in its $n$ arguments, that $\sup_{\theta\notin N_{\mathcal{H}}}\sup_{z\in A_{\bar\varepsilon}}f^{(n)}_\theta(z)<\infty$ for some $\bar\varepsilon>0$, where $\pi(N_{\mathcal{H}})=0$ and $A_{\bar\varepsilon}=\{z\in\mathcal{Y}^n:W_p(y_{1:n},z)\le\bar\varepsilon\}$, and that the prior predictive density $m(y_{1:n})=\int f^{(n)}_\theta(y_{1:n})\,\pi(d\theta)$ is positive and finite. Then the WABC posterior is well defined for all small $\varepsilon>0$ and converges strongly to the posterior $\pi(\cdot\mid y_{1:n})$ as $\varepsilon\to0$.
2. (Concentration) Let $\varepsilon_\star=\inf_\theta W_p(\mu_\star,\mu_\theta)$, and for a function $f_n$ strictly decreasing in $\varepsilon$ let $f_n^{-1}(u)=\inf\{\varepsilon>0:f_n(\varepsilon)\le u\}$. Assume $\mu^{(n)}_\theta(W_p(\mu_\theta,\hat\mu_{\theta,n})>\varepsilon)\le c(\theta)f_n(\varepsilon)$, where $f_n(\varepsilon)\to0$ for each fixed $\varepsilon$, $c$ is $\pi$-integrable and $c\le c_0$ on $\{\theta:W_p(\mu_\star,\mu_\theta)\le\delta_0+\varepsilon_\star\}$, and $\pi(W_p(\mu_\star,\mu_\theta)\le\varepsilon+\varepsilon_\star)\ge c_\pi\varepsilon^L$ for $0<\varepsilon\le\varepsilon_0$. If $\varepsilon_n\to0$, $f_n(\varepsilon_n/3)\to0$ and $P(W_p(\hat\mu_n,\mu_\star)\le\varepsilon_n/3)\to1$, then for some $C<\infty$ and every $R>0$, with probability tending to one, the WABC posterior with threshold $\varepsilon_n+\varepsilon_\star$ gives mass at most $C/R$ to

$$
\Bigl\{\theta:W_p(\mu_\star,\mu_\theta)>\varepsilon_\star+\tfrac43\varepsilon_n+f_n^{-1}(\varepsilon_n^L/R)\Bigr\}.
$$

If moreover $\theta_\star=\arg\min_\theta W_p(\mu_\star,\mu_\theta)$ exists and is well separated, $\rho_{\mathcal{H}}(\theta,\theta_\star)\le K(W_p(\mu_\theta,\mu_\star)-\varepsilon_\star)^\alpha$ near $\theta_\star$, and $f_n^{-1}(\varepsilon_n^L)\to0$, the same holds for $\{\theta:\rho_{\mathcal{H}}(\theta,\theta_\star)>K(\tfrac43\varepsilon_n+f_n^{-1}(\varepsilon_n^L/R))^\alpha\}$.

## Expansion

For part 1, write the WABC posterior density as $\pi(\theta)\int_{A_\varepsilon}f^{(n)}_\theta(z)\,dz$ normalized. By exchangeability and continuity, $\lambda(A_\varepsilon)^{-1}\int_{A_\varepsilon}f^{(n)}_\theta\,dz\to f^{(n)}_\theta(y_{1:n})$, because $W_p(y_{1:n},z)\le\varepsilon$ forces $z$ to lie within distance of order $\varepsilon$ of a permutation of $y_{1:n}$; the uniform bound on $A_{\bar\varepsilon}$ justifies dominated convergence in $\theta$, and $m(y_{1:n})\in(0,\infty)$ makes the limiting normalization positive and finite. For part 2, on the event $W_p(\hat\mu_n,\mu_\star)\le\varepsilon_n/3$, bound the acceptance probability from below for $\theta$ with $W_p(\mu_\star,\mu_\theta)\le\varepsilon_\star+\varepsilon_n/3$ using $f_n(\varepsilon_n/3)\to0$ and the prior-mass condition, and from above for $\theta$ far from the minimizing set by the triangle inequality and the tail bound with $f_n^{-1}$; the ratio of the two gives the stated mass bound.

## Depends on

- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Rejection ABC returns the tolerance-conditioned posterior](../../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Rejection ABC returns the tolerance-conditioned posterior](../../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)
- [Frazier-Martin-Robert-Rousseau asymptotics of approximate Bayesian computation](abc-posterior-concentration-and-limiting-shape.md)

## Sources

- E. Bernton, P. E. Jacob, M. Gerber and C. P. Robert, *Approximate Bayesian computation with the Wasserstein distance*, Journal of the Royal Statistical Society Series B 81(2) (2019), 235–269, Section 3, <https://doi.org/10.1111/rssb.12312>.
