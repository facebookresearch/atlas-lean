# Tolerance limits for rejection ABC with a Gaussian sample mean

For $\theta\in\mathbb R$, let $P_\theta$ give independent observations
$X_i$ the common law $\mathcal N(\theta,1)$. For $n\ge 1$ put
$S_n=n^{-1}\sum_{i=1}^n X_i$. The data have law $P_{\theta_0}$ and the
prior density $\pi$ on $\mathbb R$ is continuous and positive at $\theta_0$.
For an observed mean $s$ and tolerance $h>0$, write
$L_{n,h}(\theta;s)=P_\theta(|S_n-s|\le h)$ for the acceptance probability
on an independent simulation. The rejection approximate Bayesian
computation (ABC) posterior $\Pi_{n,h}(\cdot\mid s)$ has density proportional
to $\pi(\theta)L_{n,h}(\theta;s)$.

The targets below concern concentration around $\theta_0$, the normal
approximation centred at $S_n$, and the effect of holding the tolerance
fixed. Write $d_{\rm TV}$ for the supremum of the absolute probability
difference over Borel sets, $\varphi$ for the standard normal density and
$x^+=\max(x,0)$.

## Depends on

- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)
- [Normal location family with fixed variance](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/gaussian-mean-family.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Rejection ABC weights from a difference of distribution function values](abc-cdf-weights.md)
- [Rejection ABC acceptance probability for a Gaussian sample mean](gaussian-mean-abc-acceptance.md)
- [Law of the Gaussian sample mean](../../../../Probability/linear-models-multivariate/cochran-s-theorem/has-law-sample-mean.md)
- [Standard-normal upper-tail bound](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-ioi-le-half-exp.md)

## Expansion

- Establish $\int_{\mathbb R}L_{n,h}(\theta;s)\,d\theta=2h$ and the bound
  $L_{n,h}(\theta;s)\le 2h\sqrt n\,\varphi(\sqrt n(|\theta-s|-h)^+)$.
- For every $h_n>0$ tending to zero and every $M_n\to\infty$, establish
  convergence to zero in $P_{\theta_0}$-probability of

    $$
    \Pi_{n,h_n}\bigl(|\theta-\theta_0|>M_n\max(h_n,n^{-1/2})\mid S_n\bigr).
    $$

- When $h_n>0$ and $\sqrt n h_n\to0$, show that the difference between
  $L_{n,h_n}(\theta;s)/(2h_n\sqrt n)$ and $\varphi(\sqrt n(\theta-s))$
  tends to zero uniformly for bounded $\sqrt n(\theta-s)$.
- Establish the Bernstein–von Mises approximation for the exact posterior
  given $S_n$ and, for $h_n>0$ with $\sqrt n h_n\to0$, justify the total
  variation limit

    $$
    d_{\rm TV}\bigl(\Pi_{n,h_n}(\cdot\mid S_n),\mathcal N(S_n,1/n)\bigr)
    \longrightarrow 0\quad\text{in }P_{\theta_0}\text{-probability}.
    $$

- For fixed $h>0$, specify the mode of convergence and establish that
  $\Pi_{n,h}(\cdot\mid S_n)$ tends to the prior restricted to
  $[\theta_0-h,\theta_0+h]$ and renormalized, rather than a point mass.

## Sources

- D. T. Frazier, G. M. Martin, C. P. Robert and J. Rousseau, *Asymptotic Properties of Approximate Bayesian Computation*, [arXiv:1607.06903v4](https://arxiv.org/pdf/1607.06903v4) (2018), §2, p. 2 (rejection posterior), §3, Theorem 1, (3)–(4), p. 4 (general concentration bound), and §4.1, Theorem 2(i) and (iii), p. 6 (uniform and Gaussian limiting shapes). The general limits are background for the Gaussian targets, not a source for the stated total variation or fixed-tolerance limits. Journal edition: [*Biometrika* 105 (2018), 593–607](https://doi.org/10.1093/biomet/asy027) (not read; unverified).
