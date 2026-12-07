# Piecewise approximate Bayesian computation

For a discretely observed Markov process (for example a stochastic Lotka–Volterra or chemical reaction network), the Markov property factorises the posterior into one factor per observed transition. Running approximate Bayesian computation on each low-dimensional factor avoids summary statistics and permits very small tolerances; the factor densities are then estimated (by Gaussian or Gaussian-kernel fits) and multiplied.

- [PW-ABC factorisation of a Markov-model posterior](pw-abc-factorisation-of-a-markov-model-posterior.md)
- [Gaussian product rule for PW-ABC factors](gaussian-product-rule-for-pw-abc-factors.md)
- [Gaussian PW-ABC posterior under a Gaussian prior](gaussian-pw-abc-posterior-under-a-gaussian-prior.md)
- [Consistency of products of kernel estimates](consistency-of-products-of-kernel-estimates.md)
- [Implied likelihood of standard ABC](implied-likelihood-of-standard-abc.md)
- [Implied likelihood of piecewise ABC](implied-likelihood-of-piecewise-abc.md)
