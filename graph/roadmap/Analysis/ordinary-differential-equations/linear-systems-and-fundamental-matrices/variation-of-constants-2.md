# Transition formula with forcing

For a matrix curve `X`, an input matrix `B`, an input
`u` and initial data `(t₀, x₀)`, this is
$x(t) = X(t)X(t₀)^{-1}x₀ + \int_{t₀}^{t} X(t)X(s)^{-1}B(s)u(s)\,ds$.
The integral is oriented, so reversing the integration bounds changes its sign. The inverse
of a singular matrix is zero and the integral is zero when the integrand is not
interval-integrable. The formula therefore defines a function even without the solution
hypotheses of `variationOfConstants_isSolution`.
