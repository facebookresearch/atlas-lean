# Identification with nonclassical measurement error

When a regressor is observed with error that need not be classical, the joint, marginal and conditional densities of the outcome, the measurement, the true regressor and an instrument (or repeated measurement) are bounded, the instrument is excluded from the outcome and measurement equations, the measurement and instrument operators are injective, distinct true values give distinct outcome distributions, and a known location functional (mean, mode or a quantile) of the measurement given the truth equals the truth, then the observed density determines the outcome and measurement densities given the true regressor, and the density of the true regressor given the instrument, uniquely up to sets of probability zero.

## Idea

The observed density factors into a product of three integral operators. Dividing out the instrument leaves an operator that is diagonal in the latent variable, with the measurement-error densities as eigenfunctions and the outcome densities as eigenvalues; the source's identification argument rests on the uniqueness of that decomposition, with the location functional fixing the labels.

## Statements

- [Identification of models with nonclassical measurement error from an instrument](identification-with-nonclassical-measurement-error.md)
- [Nonclassical measurement error model with an instrument](measurement-error-model-with-instrument.md): the operators and Assumptions 1–5

## Sources

- Y. Hu and S. M. Schennach, "Instrumental variable treatment of nonclassical measurement error models", *Econometrica* 76(1):195–216, 2008, <https://doi.org/10.1111/j.0012-9682.2008.00823.x>, Section 2 and the Appendix.
