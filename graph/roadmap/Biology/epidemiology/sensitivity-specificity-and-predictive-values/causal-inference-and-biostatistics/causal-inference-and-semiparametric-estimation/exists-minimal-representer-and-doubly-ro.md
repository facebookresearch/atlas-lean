# Exists minimal Representer and doubly Robust Moment

A linear, mean-square continuous expected functional on a possibly nonclosed nuisance
subspace has a unique minimal Riesz representer in its closure. Every ambient representer
projects to this one, whose norm is the operator norm of the functional and is at most
`√Qbar`. Under residual orthogonality, the population moment equals the target when either
the regression or the minimal representer is correct, and all displayed moments are integrable.

The outcome, which is square integrable, and the covariates, whose law is `pr`, share a
probability space; the outcome need not be a function of
the covariates. Linearity concerns only the expectation of `m`. The nonnegative finite
continuity constant and positive exponent bound the extended integral of the square, with
almost-everywhere strong measurability explicit, so square integrability is a conclusion.
Residual orthogonality expresses the regression/projection condition without assuming that
projection onto a nonclosed subspace exists. `F` is the continuous extension to the closure;
its restriction has the original functional's operator norm. Riesz representation uses
`InnerProductSpace.toDual`.

## Sources

- V. Chernozhukov, W. K. Newey and R. Singh, "A simple and general debiased machine learning theorem with finite-sample guarantees", Biometrika 110 (2023), 257–264, Section 3, Assumption 1, Lemma 1 and the following doubly robust estimating equation, https://doi.org/10.1093/biomet/asac033.
