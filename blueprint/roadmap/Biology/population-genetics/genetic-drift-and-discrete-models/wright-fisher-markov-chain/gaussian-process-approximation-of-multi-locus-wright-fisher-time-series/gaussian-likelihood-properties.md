# Gaussian Likelihood Properties

If `K` is positive definite, then:
- `multivariateGaussian m K` has Lebesgue density `densityFromMoments m K`;
- `likelihoodFromMoments m K c D` is the integral over the cube of `binomialWeight c D` times
  that density;
- for positive coverages `C n` tending to infinity in every coordinate, and counts `E n ≤ C n`
  whose frequencies `E n / C n` converge to a point `q` of the cube, `coverageScale (C n) *
  likelihoodFromMoments m K (C n) (E n)` tends to `densityFromMoments m K q`, and its ratio to the
  density at `E n / C n` tends to `1`.
