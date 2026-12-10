# Weak solution of the linearized system

**Weak solution of the linearized system** (16)–(17) at the rate `u` with state `X`, in the
direction `v`, on `(0, t₀)`. `Y.N` has the lateral trace `Y.NΓ` (`IsL2H1Trace`), and the four
equations hold in the sense of `IsWeakEquation` with the diffusivities `dᵢ(t, x, Z(t, x))` of
`X`, zero initial data, the reactions
`fderiv ℝ (reaction t x) (X.densities t x) (Y.densities t x)` (the derivative of the reaction
vector at the state point of `X`, applied to the state point of `Y`), zero flux for the first
three components, and the flux `v H(NΓ - a₀) + u H'(NΓ - a₀) Y.NΓ` for the fourth, with
`H' = deriv H` and `NΓ` the trace of `X.N`.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16), (17) and Theorem 3.3.
