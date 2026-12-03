# The derivative of the inverse of an injective holomorphic map

Let `U ⊆ ℂ` be open and
let `f : ℂ → ℂ` be complex differentiable on `U` and injective on `U`. Then for every `z ∈ U` the
inverse `invFunOn f U` has derivative `(deriv f z)⁻¹` at `f z`. No hypothesis on `deriv f z` is
needed, as it is nonzero (`Complex.deriv_ne_zero_of_injOn`). `U` need not be connected.
