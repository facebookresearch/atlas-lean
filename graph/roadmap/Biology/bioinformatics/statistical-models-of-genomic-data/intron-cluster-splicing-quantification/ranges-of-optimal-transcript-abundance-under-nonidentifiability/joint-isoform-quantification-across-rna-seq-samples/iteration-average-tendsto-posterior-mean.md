# Iteration Average tendsto posterior mean

The average MSIQ estimate converges almost surely to the posterior mean of `α`
as the number of Gibbs sweeps grows, after omitting any fixed number of initial sweeps.
There are `D > 0` samples, finitely many reads, and `J = n + 1 > 0` isoforms.
Positive Beta and Dirichlet parameters, finite read likelihoods, and positive finite evidence
make conditioning valid. Zero read likelihoods are allowed.

The collapsed law `pi` integrates out `α` and `β` from the specified hierarchical posterior.
Its sweep `gibbsSweep pi` resamples each coordinate from its full conditional under `pi`.
`h_gibbs` specifies the conditional law of the next sweep given the entire finite history, rather
than only adjacent marginals.
`h_initial` and `h_ergodic` explicitly assume a stationary, ergodic Gibbs path; these are
sufficient Monte Carlo hypotheses, not a claim that finite burn-in guarantees stationarity.
This concerns increasing iteration count, with the observed reads held fixed.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, "MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification" (2016), Section 2, Lemma 2.1, https://doi.org/10.48550/arXiv.1603.05915.
