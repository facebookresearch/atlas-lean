# PAC-Bayes bounds

Generalization bounds for randomized predictors: for a prior $\pi$ fixed before seeing the data, with high probability over an i.i.d. sample the expected risk of every posterior $\rho$ is bounded by its empirical risk plus a complexity term in $\mathrm{KL}(\rho \,\|\, \pi)$. The bound holds simultaneously for all $\rho$ because of the Donsker–Varadhan change of measure inequality, applied to the exponential moments of the generalization gap that Hoeffding's lemma controls.

- [Bounds on the generalisation gap](abs-risk-sub-empirical-risk-le.md)
- [Catoni's PAC-Bayes bound](catoni-pac-bayes.md)
- [The empirical risk inherits the bounds of the loss](empirical-risk-mem-icc.md)
- [Hoeffding's lemma in centred exponential form](integral-exp-mul-sub-le.md)
- [Exponential moment of the generalisation gap for one parameter](integral-pi-exp-le.md)
- [Tonelli step](lintegral-pi-lintegral-exp-le.md)
- [Joint measurability of the exponentiated generalisation gap](measurable-of-real-exp-gap.md)
- [The risk inherits the bounds of the loss](risk-mem-icc.md)
- [Expected and empirical loss of a posterior](loss-of-a-posterior.md)
- [Exponential moment of the squared generalization gap](quadratic-exponential-moment-of-the-generalization-gap.md)
- [PAC-Bayes bound (McAllester form)](pac-bayes-bound-in-mcallester-form.md)
- [PAC-Bayes bound for finite classes](pac-bayes-bound-for-finite-classes.md)
- [PAC-Bayes-kl, Catoni and Gibbs Posterior Bounds](pac-bayes-kl-and-catoni-bounds/README.md)
- [Information-theoretic and modern PAC-Bayes generalization](information-theoretic-generalization/README.md)
- [The law of the learned hypothesis is the sample law pushed through the algorithm](hypothesis-law-eq-comp.md)
- [The empirical risk is an unbiased estimate of the population risk](integral-empirical-risk-pi.md)
- [Expected population risk as empirical risk plus generalization error](integral-risk-decomposition.md)
- [An algorithm that ignores its sample does not overfit](expected-generalization-error-const.md)

## Related topics

- [Donsker–Varadhan variational formula](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/README.md)
