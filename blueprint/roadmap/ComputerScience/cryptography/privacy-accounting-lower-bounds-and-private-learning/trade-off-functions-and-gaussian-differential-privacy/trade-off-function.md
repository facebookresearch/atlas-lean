# Trade-off functions of pairs of distributions

Let $P$ and $Q$ be measures on a common measurable space. For a test $\phi$ (a measurable function with values in $[0,1]$), the type I error is $\alpha_\phi = \int \phi \, dP$ and the type II error is $\beta_\phi = 1 - \int \phi \, dQ$. The **trade-off function** of $P$ and $Q$ is the real infimum

$$
T(P, Q)(\alpha) = \inf\{\beta_\phi : \alpha_\phi \le \alpha\}, \qquad \alpha \in [0,1].
$$

For probability distributions $P$ and $Q$, where $\phi$ gives the probability of rejecting the null hypothesis $P$, this is the trade-off function of the source.

## Remarks

The source's claims beyond the statement above. For probability distributions, the remark after Definition 2.1: "the minimal β_φ can be achieved by the likelihood ratio test" ([Likelihood-ratio attainment of the trade-off function](tradeoff-likelihood-ratio-attainment.md)).

## Sources

- J. Dong, A. Roth, W. J. Su, "Gaussian Differential Privacy", Journal of the Royal Statistical Society Series B 84 (2022), arXiv:1905.02383, Definition 2.1.
