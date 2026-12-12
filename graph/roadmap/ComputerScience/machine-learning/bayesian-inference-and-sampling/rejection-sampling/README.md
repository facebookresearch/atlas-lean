# Rejection sampling

- [Biased coin](coin.md)
- [Acceptance probability](accept-prob.md)
- [One round of rejection sampling](trial.md)
- [Probability that a round proposes and accepts a given point](trial-apply-true.md)
- [Probability that a round accepts](tsum-trial-true.md)
- [Probability that a round rejects](tsum-trial-false-add.md)
- [Conditional on acceptance, the proposal has the target law](trial-true-div-tsum.md)
- [Rejection sampling outputs the target law](tsum-rejections-mul-trial.md)
- [Uniqueness for the first-step equation of rejection sampling](eq-of-first-step.md)

- [Rejection ABC returns the tolerance-conditioned posterior](abc-rejection-target-law-and-zero-tolerance-disc.md)

- [Local-linear regression adjustment in approximate Bayesian computation](abc-local-linear-regression-adjustment-beaumont.md)
- [Concentration and asymptotic normality of rejection ABC in the Gaussian location model](abc-posterior-concentration-in-the-gaussian-loca.md)
- [Rejection ABC with an integer summary targets a mixture of posteriors](abc-integer-summary-mixture-of-posteriors.md)
- [Rejection ABC with an integer summary is exact below the gap](abc-integer-summary-exact-below-the-gap.md)
- [Poisson versus geometric: the Bayes factor based on the sum](poisson-geometric-summary-bayes-factor-gap.md)

Exactness of rejection ABC below the tolerance gap is stated above for integer-valued summaries, the form that S. A. Sisson, Y. Fan and M. A. Beaumont, "Overview of ABC", Chapter 1 of the *Handbook of Approximate Bayesian Computation* (2018), eq. (2), settles. Status (12 December 2026): no settled source is known for the same statement for a summary in a separable metric space, at an isolated point of the support of the summary's law. For continuous summaries, P. Fearnhead and D. Prangle, "Constructing summary statistics for approximate Bayesian computation: semi-automatic approximate Bayesian computation", *Journal of the Royal Statistical Society Series B* 74(3) (2012), 419–474, Lemma 1 (numbering of arXiv:1004.1112v2), gives the small-tolerance behaviour of the acceptance probability instead: under conditions on the marginal density $\pi(s)$ of the summary at $s_{\rm obs}$ and on the kernel, the average acceptance probability of rejection ABC with bandwidth $h$ is $\pi(s_{\rm obs})h^d+o(h^d)$ as $h\to0$, where $d$ is the dimension of the summary.
