# Weak scalar equation with flux boundary data

**Weak scalar equation with flux boundary data** on `Q = (0, τ) × Ω`, for the density `Z`
with weak gradient `DZ`, diffusivity values `a`, reaction values `F`, initial value `Z₀` and
boundary flux `g`: the weak form, with the time derivative on `θ`, of `∂ₜZ = ∇ · (a ∇Z) + F` in
`Q` with `a ∂_ν Z = g` on `S` and `Z(0) = Z₀`. Explicitly, `Z ∈ L²(0, τ; H¹(Ω))` (`IsL2H1`), `Z`
is continuous into `L²(Ω)` on `[0, τ]` (`IsContL2`) with `Z(0) = Z₀` almost everywhere in `Ω`,
and for every `θ ∈ C_c^∞((0, τ))` and every `ζ ∈ H¹(Ω)` with weak gradient `Dζ` and trace `ζΓ`,
`∫_Q (-θ' Z ζ + θ (a ∇Z · ∇ζ - F ζ)) = ∫_Σ θ g ζΓ`,
with `Q` carrying `cylMeasure τ Ω` and `Σ = (0, τ) × S` carrying `lateralMeasure τ Ω`.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Definition 2.1.
