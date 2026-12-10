# Reduced Petrov–Galerkin system

If the column spans of `V` and `W` are the trial and
test spaces, respectively, the projection conditions are equivalent to finding `y` with
`x = x₀ + V *ᵥ y` and `(Wᵀ * A * V) *ᵥ y = Wᵀ *ᵥ (b - A *ᵥ x₀)`. In particular this holds
for basis matrices of equal-dimensional spaces; column independence is not needed for the
characterization.
