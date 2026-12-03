# Has Deriv At score

Along a differentiable matrix curve `V` with velocity `H`, hold `A` fixed and
differentiate the expression `(yᵀ P A P y − tr(P A))/2`. If `V t` and `Xᵀ (V t)⁻¹ X` are
invertible, the derivative is `(tr(P H P A) − yᵀ P H P A P y − yᵀ P A P H P y)/2`. This
calculus identity retains both quadratic orders and needs no symmetry. The differentiated
expression is a Gaussian restricted-likelihood score when `X` has full column rank, `V` is a
locally positive definite covariance curve and `A` is a covariance direction there (for example,
a symmetric raw component). Units alone do not give this interpretation.
