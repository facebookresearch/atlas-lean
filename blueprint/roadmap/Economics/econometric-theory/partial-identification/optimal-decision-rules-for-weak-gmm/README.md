# Optimal decision rules for weakly identified GMM

When the moment conditions of a GMM model identify only a set under the limiting data distribution and the data approach it at the root-$n$ rate, the best attainable large-sample risk of any decision rule is bounded by that of a rule in an experiment that observes a Gaussian process with unknown mean function vanishing at the true parameter. With a finite identified set, the mean function can be reparameterized to separate the structural parameter from a linear nuisance space, and quasi-Bayes decision rules are built from the continuously updating GMM objective. The source's optimal similar tests and its results on the concentration of feasible quasi-posteriors are not stated here.

## Idea

Even under weak identification, the scaled sample moment function is approximately a Gaussian process whose mean is zero at the true parameter, so optimal procedures can be sought in that limit experiment. There no rule is uniformly best, and the paper disciplines the tradeoffs with priors. Reparameterizing the mean function separates the structural parameter from a linear nuisance space; invariance then singles out priors proportional to the nuisance covariance, whose diffuse limit is the quasi-likelihood $\exp\{-Q(\theta)/2\}$. The source also builds weighted-average-power optimal similar tests on the same integrated likelihood and studies the concentration of feasible quasi-posteriors.

## Statements

- [Asymptotic representation theorem for weakly identified GMM](asymptotic-representation-for-weakly-identified-gmm.md)
- [Reparameterization of the Gaussian experiment with a finite identified set](reparameterization-of-the-finite-gaussian-experiment.md)
- [Weakly identified GMM and its Gaussian process experiment](weakly-identified-gmm-and-its-gaussian-process-experiment.md): the model and the limit experiment
- [Quasi-Bayes decision rules for GMM](quasi-bayes-decision-rules.md): the quasi-posterior and its decision rules

## Sources

- I. Andrews and A. Mikusheva, "Optimal decision rules for weak GMM", *Econometrica* 90(2):715–748, 2022, <https://doi.org/10.3982/ECTA18678>, Sections 2–5 and Appendix A.
