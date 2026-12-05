# Score

The coordinate derivative of the full-design expression `logLikelihood`, varying only
`σᵢ`. This uses Lean's total `deriv`. For full-column-rank `X` and positive definite `V` at
the point, it is a Gaussian REML score when the coordinate stays in the covariance model
locally, as it does for symmetric `Aᵢ`. Off such a path it has no such interpretation.
