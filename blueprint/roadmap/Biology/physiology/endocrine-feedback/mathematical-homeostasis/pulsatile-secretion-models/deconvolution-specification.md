# Deconvolution Specification

The data of the sparse cortisol deconvolution model for a noise law `noiseLaw` on the 144
observations, each field fixed by its equation. Write `Aθ*y₀ + Bθ*u` for the mean series of
`initialResponse` and `inputResponse`, call rates feasible when `θ₁ > θ₂ ≥ 0` and `4*θ₂ ≤ θ₁`,
and let `J(θ, u) = (1/2) * ∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2 + lam * ∑ j, |u j|^p`.
* `observationLaw θ y₀ u`, for `θ₁ > θ₂ ≥ 0` and a nonnegative input `u`, is the law of
  `Aθ*y₀ + Bθ*u + v` for `v` drawn from `noiseLaw`.
* `sparseInfimum y y₀` is the infimum of `∑ r, (y r - (Aθ*y₀ + Bθ*u) r)^2` over feasible rates
  and nonnegative inputs with at least 15 and at most 22 nonzero entries.
* For `lam > 0` and `0 < p ≤ 2`, `relaxedSolutions y y₀ lam p` is the set of minimizers of `J`
  over feasible rates and nonnegative inputs, and `coordinateIterations y y₀ lam p` is the set
  of sequence pairs satisfying `idealIterates y y₀ lam p`.
* `cappedInputOutputs cap` is the set of nonnegative inputs with at most `cap` nonzero entries,
  the admissible outputs of the source's FOCUSS-type reweighted-norm update, not identified
  with the ideal input minimizer.
* `selectableWeights fit` is `sparsityWeights fit`, and `gcvChoices fit gcvScore` is the set of
  weights in `sparsityWeights fit` at which the supplied score `gcvScore` is least on that set;
  no score formula or existence of a least weight is imposed.
