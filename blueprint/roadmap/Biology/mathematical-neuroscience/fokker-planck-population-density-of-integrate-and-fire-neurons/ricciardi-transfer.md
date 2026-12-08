# Ricciardi Transfer

Ricciardi's population transfer function
`(tref + τ √π ∫_{(Vr - VL - μ)/σ}^{(θ - VL - μ)/σ} e^{u²} (1 + erf u) du)⁻¹`
(Deco et al. 2008, Eq. 31), the stationary rate for membrane time constant `τ`, leak `VL`,
threshold `θ`, reset `Vr`, refractory period `tref` and input mean `μ` and noise `σ`.
It is the source's rate for `τ > 0`, `σ > 0` and `Vr < θ`. Lean's convention gives `0`
where the bracket vanishes.
