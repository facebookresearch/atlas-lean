# Bernoulli parameter posterior after an adaptive history

Let $\pi$ be any policy on $k$
arms, let $\rho = \mathrm{Beta}(1, 1)^{\otimes k}$ be the prior on parameter vectors
$q \in \mathbb{R}^k$, and let $h$ be a history of $t$ rounds whose rewards are all $0$ or $1$.
Let $L_h(q) = \mathbb{P}_{q, \pi}(\{h\})$ be the probability of $h$ under the canonical law of
$t$ rounds of $\pi$ on the Bernoulli bandit with parameters $q$, and $Z(h) = \int L_h \, d\rho$
its prior predictive probability. If $Z(h) \ne 0$, then

$$Z(h)^{-1} \cdot (L_h \, \rho) = \bigotimes_i \mathrm{Beta}\big(1 + s_i(h),\ 1 + f_i(h)\big),$$

where $L_h \, \rho$ is the measure with density $L_h$ with respect to $\rho$, $s_i(h)$ is the
number of rounds of $h$ in which arm $i$ paid $1$, and $f_i(h) = n_i(h) - s_i(h)$ the number in
which it paid $0$, $n_i(h)$ being its number of pulls.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:4) (with prior $\mathrm{Beta}(\alpha, \beta)$ and a Bernoulli trial the posterior is $\mathrm{Beta}(\alpha + 1, \beta)$ or $\mathrm{Beta}(\alpha, \beta + 1)$; uniform priors, Algorithm 1); the source does not state this normalization identity for adaptively collected histories under an arbitrary policy.
