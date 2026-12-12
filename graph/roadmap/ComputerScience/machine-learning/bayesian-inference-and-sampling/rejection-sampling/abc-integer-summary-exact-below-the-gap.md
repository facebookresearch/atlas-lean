# Rejection ABC with an integer summary is exact below the gap

Let $\mu$ be a prior probability measure on a standard Borel parameter space and $P_\theta$ a probability kernel for simulated data. Let the summary $S$ of the data be measurable with values in $\mathbb Z$, let $s_{\rm obs}\in\mathbb Z$ be the observed summary, take the discrepancy $|S(x)-s_{\rm obs}|$, and let $\nu(\{s\})=\int P_\theta(S=s)\,\mu(d\theta)$ be the prior predictive probability of $S=s$. Suppose $\nu(\{s_{\rm obs}\})>0$, and let

$$\gamma=\inf\{|s-s_{\rm obs}|:\ s\in\mathbb Z,\ s\ne s_{\rm obs},\ \nu(\{s\})>0\},$$

with $\gamma=\infty$ when $s_{\rm obs}$ is the only value of positive prior predictive probability. Then $\gamma\ge1$, and for every tolerance $0\le\varepsilon<\gamma$, in particular every $\varepsilon<1$, the [rejection ABC target](abc-rejection-target-law-and-zero-tolerance-disc.md) is exactly the posterior given the observed summary:

$$\pi_\varepsilon(d\theta)=\frac{P_\theta(S=s_{\rm obs})\,\mu(d\theta)}{\nu(\{s_{\rm obs}\})}.$$

## Depends on

- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

- [Rejection ABC with an integer summary targets a mixture of posteriors](abc-integer-summary-mixture-of-posteriors.md)

## Sources

- S. A. Sisson, Y. Fan and M. A. Beaumont, "Overview of ABC", Chapter 1 of S. A. Sisson, Y. Fan and M. A. Beaumont (eds.), *Handbook of Approximate Bayesian Computation*, Chapman and Hall/CRC, 2018, pp. 3–54, <https://doi.org/10.1201/9781315117195-1>; read in the authors' copy arXiv:1802.09720v1 ("Overview of Approximate Bayesian Computation"), with the numbering of v1. The statement is a reading of Section 3.2, eq. (2), the mixture $\sum_{h'=-h^*}^{h^*}\Pr(n=n_{\rm obs}+h')\,\pi(\lambda\mid n_{\rm obs}+h')$, with its terms of zero prior predictive probability removed: below the gap only the term $h'=0$ is left. The same section states the case of zero tolerance: "For $h=0$ we obtain $\lim_{N\to\infty}\hat\pi(\lambda\mid n_{\rm obs})=\pi(\lambda\mid n_{\rm obs})$".
