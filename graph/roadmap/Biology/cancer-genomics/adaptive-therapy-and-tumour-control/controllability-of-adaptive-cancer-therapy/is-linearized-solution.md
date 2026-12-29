# Weak solution of the linearized system

**Weak solution of the linearized system** (16)–(17) at the rate `u` with state `X`, in the
direction `v`, on `(0, t₀)`. `Y.N` has the lateral trace `Y.NΓ` (`IsL2H1Trace`), and the four
equations hold in the sense of `IsWeakEquation` with the diffusivities `dᵢ(t, x, Z(t, x))` of
`X`, zero initial data, the reactions
`fderiv ℝ (reaction t x) (X.densities t x) (Y.densities t x)` (the derivative of the reaction
vector at the state point of `X`, applied to the state point of `Y`), zero flux for the first
three components, and the flux `v H(NΓ - a₀) + u H'(NΓ - a₀) Y.NΓ` for the fourth, with
`H' = deriv H` and `NΓ` the trace of `X.N`.

This is the system that the source prints, taken at the state for `u`. (In (16) the diffusivities
stand without arguments, the derivatives of the reactions are taken at points between the states
for `u` and for `u + ε v`, and the drug term of the second equation is printed with `∂F₁/∂U`, a
misprint for `∂F₂/∂U`.) Like (16), it has no flux `∂_z dᵢ(t, x, Z) Ẑ ∇Z`, with `Z` a density of
`X` and `Ẑ` the same component of `Y`, for the change of the diffusivities with the density. So it
is the linearization of the state system (3)–(5) when the diffusivities do not depend on the
density.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16), (17) and Theorem 3.3.
