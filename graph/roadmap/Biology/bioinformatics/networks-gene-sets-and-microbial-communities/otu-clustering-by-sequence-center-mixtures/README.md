# OTU clustering by sequence-center mixtures

## The kernel

- [Distance-based Gaussian kernel](kernel.md)
- [Closed form of the kernel](kernel-eq.md)
- [The kernel vanishes at nonpositive variance](kernel-of-nonpos.md)
- [The kernel is positive](kernel-pos.md)
- [The kernel is at most its value at distance zero](kernel-le.md)
- [Closer sequences get a larger kernel](kernel-lt-kernel.md)
- [Kernel cut off at distance 15](trunc-kernel.md)
- [Bound on the cut-off error](kernel-sub-trunc-kernel-le.md)

## The mixture with latent labels

- [Weight of a sequence and a cluster label](joint.md)
- [The mixture density](marginal-joint.md)
- [Likelihood of the observed sequences](likelihood.md)
- [Probability of a label vector](label-prob.md)
- [Likelihood of the sequences given the labels](cond-likelihood.md)
- [The labels have total probability one](sum-label-prob.md)
- [Marginalizing the labels gives the mixture likelihood](sum-label-prob-mul-cond-likelihood.md)
- [Posterior of the labels factorizes into responsibilities](label-prob-mul-cond-likelihood-div-likel.md)
- [The mixture density is positive](marginal-joint-pos.md)
- [Responsibilities sum to one](sum-posterior-joint.md)
- [Log-likelihood of the mixture](log-lik-joint.md)
- [An empty mixture has likelihood zero](likelihood-eq-zero-of-is-empty.md)

## Variance bounds and resolution

- [Variances in `(1, 9/4)` are standard deviations in `(1, 3/2)`](sqrt-mem-icc-one-iff.md)
- [Variances in `(9/4, 25/4)` are standard deviations in `(3/2, 5/2)`](sqrt-mem-icc-nine-quarters-iff.md)
- [Variances at most `9/4` keep more than 95% of the kernel's law within distance 3](gaussian-real-ioo-neg-three-three-gt.md)
- [Variances at most `25/4` keep more than 95% of the kernel's law within distance 5](gaussian-real-ioo-neg-five-five-gt.md)

## Priors

- [Symmetric Dirichlet prior on the weights](weight-prior.md)
- [Prior on the cluster variances](var-prior.md)
- [Prior on the center sequences](center-prior.md)
- [Joint prior for `n + 1` clusters](prior.md)
- [Masses of single center maps](center-prior-singleton.md)
- [The center prior is a probability measure](is-probability-measure-center-prior.md)
- [The joint prior is carried by valid parameters](ae-prior.md)
- [The joint prior is a probability measure](is-probability-measure-prior.md)

## Likelihood bounds and posteriors

- [Upper bound on the likelihood](likelihood-le.md)
- [Lower bound on the likelihood](le-likelihood.md)
- [Evidence for `n + 1` clusters](evidence.md)
- [Posterior given the number of clusters](param-posterior.md)
- [The evidence is finite](evidence-le.md)
- [The evidence is positive](evidence-pos.md)
- [The posterior given the number of clusters is a probability measure](is-probability-measure-param-posterior.md)
- [Unnormalized posterior weight of `n + 1` clusters](cluster-weight.md)
- [Posterior on the number of clusters](cluster-posterior.md)
- [The posterior on the number of clusters is a probability measure](is-probability-measure-cluster-posterior.md)
