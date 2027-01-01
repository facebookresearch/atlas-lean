# Rejection ABC with an integer summary is exact at tolerance below one

Let $\mu$ be a prior probability measure on a standard Borel parameter space and $P_\theta$ a probability kernel for simulated data. Let the summary $S$ of the data be measurable with values in $\mathbb Z$, let $s_{\rm obs}\in\mathbb Z$ be the observed summary, take the discrepancy $|S(x)-s_{\rm obs}|$, and let $\nu(\{s\})=\int P_\theta(S=s)\,\mu(d\theta)$ be the prior predictive probability of $S=s$. Suppose $\nu(\{s_{\rm obs}\})>0$. Then for every tolerance $0\le\varepsilon<1$, the [rejection ABC target](abc-rejection-target-law-and-zero-tolerance-disc.md) is exactly the posterior given the observed summary:

$$\pi_\varepsilon(d\theta)=\frac{P_\theta(S=s_{\rm obs})\,\mu(d\theta)}{\nu(\{s_{\rm obs}\})}.$$

## Depends on

- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

- [Rejection ABC with an integer summary targets a mixture of posteriors](abc-integer-summary-mixture-of-posteriors.md)

## Remarks

Integer values are not essential. Let the summary $S$ take values in a separable metric space $(\mathcal S,d)$, with the discrepancy $d(S(x),s_{\rm obs})$, let $\nu$ be its law under the prior predictive distribution, and let $s_{\rm obs}$ be an isolated point of the support of $\nu$ (for instance, the support is finite and contains $s_{\rm obs}$). Then $\nu(\{s_{\rm obs}\})>0$, the gap

$$\gamma=\inf\{d(s,s_{\rm obs}):s\in\operatorname{supp}\nu,\ s\ne s_{\rm obs}\}$$

is positive (with $\gamma=\infty$ if $\operatorname{supp}\nu=\{s_{\rm obs}\}$), and $\pi_\varepsilon$ is the posterior given $S=s_{\rm obs}$ for every tolerance $0\le\varepsilon<\gamma$. The reason is that $\nu(\operatorname{supp}\nu)=1$: a small ball around $s_{\rm obs}$ has positive measure and meets the support only in $s_{\rm obs}$, and for $\varepsilon<\gamma$ the acceptance event $\{d(S,s_{\rm obs})\le\varepsilon\}$ equals $\{S=s_{\rm obs}\}$ up to an event of prior predictive probability zero.

## Sources

- P. Fearnhead and D. Prangle, *Constructing summary statistics for approximate Bayesian computation: semi-automatic approximate Bayesian computation*, Journal of the Royal Statistical Society Series B (2012) (not read; unverified), background on the choice of summaries only.
- S. A. Sisson, Y. Fan and M. A. Beaumont, "Overview of ABC", Chapter 1 of S. A. Sisson, Y. Fan and M. A. Beaumont (eds.), *Handbook of Approximate Bayesian Computation*, Chapman and Hall/CRC, 2018, pp. 3–54, <https://doi.org/10.1201/9781315117195-1>; read in the authors' copy arXiv:1802.09720v1 ("Overview of Approximate Bayesian Computation"), with the numbering of v1. Section 3.2, eq. (2), where $h^*$ is the largest integer with $\|h^*\|\le h$, and the paragraph after it: for integer observations the tolerance $h=0$ selects the observed value, and the estimate $\hat\pi(\lambda\mid n_{\rm obs})$ from $N$ draws has the limit $\lim_{N\to\infty}\hat\pi(\lambda\mid n_{\rm obs})=\pi(\lambda\mid n_{\rm obs})$.
