# Canonical-link score and Hessian identities

The canonical-link GLM identities for a score `score` and Hessian `hess`, given a mean function
`mean` and a variance function `weight`: `score β = Xᵀ (y - μ(β))` and `hess β = -Xᵀ W(β) X`,
where `μᵢ(β) = mean (X β)ᵢ` and `W(β) = diag (weight (X β)ᵢ)`. The Hessian identity does not
involve `y`.
