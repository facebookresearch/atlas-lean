# Fisher

The integral of `observed` against `multivariateGaussian` with mean argument `X b` and
matrix argument `V = ∑ σᵢ Aᵢ`. For full-column-rank `X`, symmetric components and positive
definite `V` at the point, this is the Fisher information: the expectation under `N(X b, V)`
of the negative mixed Hessian of the restricted log likelihood. The integral and the Gaussian
constructor are total; their use alone does not make `V` a covariance or the result Fisher
information.
