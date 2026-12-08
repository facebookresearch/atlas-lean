# Solves Maxwell

A pair of continuously differentiable fields `E, H : Ω × J → ℝ³` solves the
source-free Maxwell equations in a homogeneous isotropic linear medium of
permittivity `ε > 0`, permeability `μ > 0` and conductivity `σ ≥ 0` when
`∇ ⬝ E = 0`, `∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH` and `∇ ⨯ H = σ E + ε ∂ₜE` on
`Ω × J`, with `D = ε E`, `B = μ H` and conduction current `σ E` as constitutive
assumptions (no free charge or impressed current). Here `Ω` is open and `J` is an
open interval (`IsOpen J` and `J.OrdConnected`).
