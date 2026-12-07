# First-order matrix exponential derivative approximation

Gradient-based fitting of continuous-time Markov chain substitution and phylogeographic models needs the derivative of $e^{tQ}$ with respect to the rate matrix $Q$. The naive approximation $t e^{tQ} J$ has an explicit error that, after an affine-in-$t$ correction, decays exponentially in time, and for random rate matrices the error shrinks as the state space grows.

- [Derivative Error](derivative-error.md)
- [Affine-corrected error bound for the first-order matrix exponential derivative](affine-corrected-error-bound-for-the-first-order-matrix-exponential-derivative.md)
- [Singular values of random rate matrices and the blessing of dimensionality](singular-values-of-random-rate-matrices-and-the-blessing-of-dimensionality.md)
