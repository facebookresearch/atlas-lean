# Rejection ABC with an integer summary targets a mixture of posteriors

Let $\mu$ be a prior probability measure on a standard Borel parameter space and $P_\theta$ a probability kernel for simulated data. Let the summary $S$ of the data be measurable with values in $\mathbb Z$, let $s_{\rm obs}\in\mathbb Z$ be the observed summary, and take the discrepancy $|S(x)-s_{\rm obs}|$ and a tolerance $\varepsilon\ge0$. Write $\nu$ for the prior predictive law of $S$,

$$\nu(\{s\})=\int P_\theta(S=s)\,\mu(d\theta)\qquad(s\in\mathbb Z),$$

and, for every $s$ with $\nu(\{s\})>0$, write $\pi(d\theta\mid S=s)=P_\theta(S=s)\,\mu(d\theta)/\nu(\{s\})$ for the posterior given $S=s$. Assume

$$Z_\varepsilon=\sum_{k\in\mathbb Z,\ |k|\le\varepsilon}\nu(\{s_{\rm obs}+k\})>0 .$$

Then the [rejection ABC target](abc-rejection-target-law-and-zero-tolerance-disc.md) $\pi_\varepsilon$, the law of the parameter that rejection ABC returns, is the mixture of the posteriors given the summary values within $\varepsilon$ of $s_{\rm obs}$, weighted by their prior predictive probabilities:

$$\pi_\varepsilon=\sum_{\substack{k\in\mathbb Z,\ |k|\le\varepsilon\\ \nu(\{s_{\rm obs}+k\})>0}}\frac{\nu(\{s_{\rm obs}+k\})}{Z_\varepsilon}\;\pi(\,\cdot\mid S=s_{\rm obs}+k).$$

The sum is finite, over the integers $k$ with $|k|\le\varepsilon$, and $Z_\varepsilon$ is the acceptance probability $\int P_\theta(|S-s_{\rm obs}|\le\varepsilon)\,\mu(d\theta)$ of one attempt.

## Depends on

- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

None.

## Sources

- S. A. Sisson, Y. Fan and M. A. Beaumont, "Overview of ABC", Chapter 1 of S. A. Sisson, Y. Fan and M. A. Beaumont (eds.), *Handbook of Approximate Bayesian Computation*, Chapman and Hall/CRC, 2018, pp. 3–54, <https://doi.org/10.1201/9781315117195-1>; read in the authors' copy arXiv:1802.09720v1 ("Overview of Approximate Bayesian Computation"), with the numbering of v1. Section 3.2, eq. (2), gives, for the likelihood-free rejection sampler with acceptance $|n-n_{\rm obs}|\le h$ in the limit of many draws, weights proportional to the predictive masses $\Pr(n=n_{\rm obs}+h')$ on the posteriors $\pi(\lambda\mid n_{\rm obs}+h')$ with $|h'|\le h^*$, where $h^*$ is the largest integer with $|h^*|\le h$. Its sum is not normalized: restricted to the accepted values of positive predictive mass, it has to be divided by the acceptance probability, as in the display for $\pi_\varepsilon$ above. Section 7.1, eq. (13), gives the target $\pi_{\rm ABC}(\theta\mid s_{\rm obs})\propto\int K_h(\|s-s_{\rm obs}\|)\,p(s\mid\theta)\,\pi(\theta)\,ds$ for any model and summary statistic, of which a uniform kernel gives rejection ABC, with the indicator acceptance used here (Section 6, eqs. (4) and (5)).
