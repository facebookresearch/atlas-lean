# Trade-off functions of pairs of distributions

Let $\Omega$ be a measurable space and $P$ and $Q$ measures on $\Omega$. For a test $\phi$ (a measurable function with values in $[0,1]$), the type I error is $\alpha_\phi = \int \phi \, dP$ and the type II error is $\beta_\phi = 1 - \int \phi \, dQ$. The **trade-off function** of $P$ and $Q$ is the real infimum

$$
T(P, Q)(\alpha) = \inf\{\beta_\phi : \alpha_\phi \le \alpha\}, \qquad \alpha \in [0,1].
$$

An integral of a function that is not integrable is taken to be $0$, and the infimum of a set of reals that is not bounded below is taken to be $0$. Neither case arises when $P$ and $Q$ are finite: every measurable test is then integrable, and every type II error is at least $1 - Q(\Omega)$.

For probability distributions $P$ and $Q$, where $\phi$ gives the probability of rejecting the null hypothesis $P$, this is the trade-off function of the source.

## Remarks

The source's claims beyond the statement above. For probability distributions, the remark after Definition 2.1: "the minimal β_φ can be achieved by the likelihood ratio test" ([Likelihood-ratio attainment of the trade-off function](tradeoff-likelihood-ratio-attainment.md)).

## Sources

- J. Dong, A. Roth, W. J. Su, "Gaussian Differential Privacy", Journal of the Royal Statistical Society Series B 84 (2022), arXiv:1905.02383, Definition 2.1.
