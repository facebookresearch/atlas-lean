# The draw law is the product of conjugate posteriors

For every history $h$, $\Pi_h$ is the
product over the arms of the posterior of the uniform prior $\mathrm{Beta}(1, 1)$ after
observing $s_i(h)$ successes in $n_i(h)$ trials of the binomial model:

$$\Pi_h = \bigotimes_i \big(\mathrm{Bin}(n_i(h), \cdot)^\dagger \mathrm{Beta}(1, 1)\big)(s_i(h)),$$

where $\kappa^\dagger \mu$ denotes the posterior kernel of the prior $\mu$ and the likelihood
kernel $\kappa$.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:4) (with prior $\mathrm{Beta}(\alpha, \beta)$ and a Bernoulli trial, the posterior is $\mathrm{Beta}(\alpha + 1, \beta)$ or $\mathrm{Beta}(\alpha, \beta + 1)$); the source does not state this product form.
