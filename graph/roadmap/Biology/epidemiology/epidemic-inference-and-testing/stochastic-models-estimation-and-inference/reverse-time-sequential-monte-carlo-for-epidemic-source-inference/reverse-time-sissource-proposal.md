# Reverse-time SIS source proposal and likelihood estimator

On a finite nonempty
network, normalize the SIS rates with recovery `β`, infection `α` per infected neighbor,
and total uniform immigration `γ` from the empty state. Observe the first size-`M` set `R`.
The source posterior conditions on that observation before the positive-time return to empty.
Assume positive observation probability, positive `β`, `γ`, `ε` and bias weights, and `α ≥ 0`.

The frozen-neighbor masses define an approximation, not the true conditional law. Replacing
the stopped Green ratio in Nagasawa's expression by `approximateRatio`, restricting predecessors
below `M`, and normalizing gives a Markov proposal covering every admissible forward edge.
The imported `greenRatio_eq_conditionalSamplingRatio` explains the coordinate substitution
only under its survival-conditioned, time-independent conditional-law hypothesis and positive
finite occupation and denominator hypotheses; none is asserted for this approximation.
Forward/proposal factors give sequential importance particles (the no-resampling instance of
SMC), unbiased source likelihood estimates and the indicated normalized posterior identity.
The ratio of sampled likelihoods estimates the posterior; unbiasedness is asserted for the
likelihood estimates, not their ratio.

On an `r × c` grid, take `G := gridGraph r c` and `w := gridCentroidWeight`.
Its directional neighbor indicators and signs give the source's powers-of-two weight.
Nonempty grids require `0 < r` and `0 < c`.
The source reports experiments on grids up to `100 × 100` whose likelihood maximizers
concentrate on one or two neighboring vertices near
the true source. This empirical report supplies no universal or quantified concentration theorem.

## Sources

- J. Koskela, D. Spanò and P. A. Jenkins, "Inference and rare event simulation for stopped Markov processes via reverse-time sequential Monte Carlo", arXiv:1603.02834 (2016), Sections 2–3 and 4.3, https://doi.org/10.48550/arXiv.1603.02834; Statistics and Computing 28 (2018), 131–144, https://doi.org/10.1007/s11222-017-9722-1.
