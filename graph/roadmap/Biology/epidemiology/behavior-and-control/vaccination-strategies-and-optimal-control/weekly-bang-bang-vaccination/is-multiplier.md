# Pontryagin multipliers of a process

The multipliers of the source's maximum principle:
a scalar `λ₀ ≥ 0`, adjoints `ψˢ`, `ψˣ` and `ψⱽ` that are absolutely continuous on `[0, T]` and
solve, in integral form,

`ψ̇ᵢˢ = (ψᵢˢ - ψ₁^{x⁽ⁱ⁾}) fᵢ(x) - ((ψⱽ - λ) nᵢ - ψᵢˢ) uᵢ + rᵢ uᵢ`,

`ψ̇ₖ^{x⁽ⁱ⁾} = ∑ⱼ (ψⱼˢ - ψ₁^{x⁽ʲ⁾}) s⁽ʲ⁾ ∂fⱼ/∂xₖ⁽ⁱ⁾ - ∑ₗ ψₗ^{x⁽ⁱ⁾} ∂gₗ/∂xₖ + λ₀ nᵢ ∂f₀/∂xₖ`,

`ψ̇ⱽ = 0`,

with `ψˢ(T) = ψˣ(T) = 0` and `ψⱽ(T) = -λ₀ c_v`; a state-constraint multiplier `λ` that is
constant on every interval where `V < Dε`, left-continuous on `(0, T)`, nonincreasing, with
`λ(T) = 0` (hence `λ ≥ 0`); and nonnegative measurable bounded multipliers `r`, `r'` of the
mixed constraint (the source's `rⱼ` and `r_{j+K}`) satisfying the stationarity and
complementarity conditions almost everywhere. The multipliers do not all vanish.

## Sources

- L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section III, the conditions (10)-(14) and the properties (i)-(iii) of `λ`.
