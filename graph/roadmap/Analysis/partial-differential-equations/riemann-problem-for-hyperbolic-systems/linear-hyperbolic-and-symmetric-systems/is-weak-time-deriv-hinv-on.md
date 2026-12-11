# Distributional time derivative represented by a scalar and a flux

On `(0,T) × U`, `u′`,
`f0` and every `Fᵢ` are locally integrable, and `∬ u′ ∂ₜψ = −∬ (f0 ψ + ∑ᵢ Fᵢ ∂ᵢψ)` for every
`ψ ∈ C_c^∞((0,T) × U)` (`IsCylinderTestFunction`), with `timeDeriv` and the classical spatial
partial derivatives `partialDeriv`. The weak-solution definition separately requires `f0` and
every `Fᵢ` to belong to `L²(0,T;L²(U))` (`MemLqSobolev`).

This is the distributional identity used for the second time derivative in the hyperbolic weak
formulation of L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 7.2.1.
