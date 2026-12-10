# Molar reaction Gibbs energy at zero inner potential, its standard value and the affinity

Molar reaction Gibbs energy, its standard value, and reaction affinity for finitely many
species. The real stoichiometric numbers `ν i` are positive for products and negative for
reactants. The fixed functions `μ₀ i T` specify the chosen standard chemical potentials.

The requested functions `ΔrG`, `ΔrG₀`, and `A` are in J mol⁻¹, per unit advancement of the
reaction as written. At positive temperature, `ΔrG = ∑ i, ν i * μ i`, with each activity
inferred by the existing `relativeActivity` at zero inner potential (the electrical term
vanishes). The standard value is `ΔrG₀ = ∑ i, ν i * μ₀ i T`; its arguments encode dependence
only on temperature and the fixed standard states for a fixed reaction. Scaling every `ν i`
by a real `c` scales both energies by `c`, and `A = -ΔrG`.

Finiteness makes the species sums explicit. `hR`, positive temperature, and positive activities
are the physical domain of the imported activity model; the standard sum is defined for all
real temperatures.

## Sources

- H. DeVoe, *Thermodynamics and Chemistry*, 2nd ed., Chemistry LibreTexts edition, §11.8.1, Eqs. (11.8.2)–(11.8.3), and §11.7, Eqs. (11.7.1)–(11.7.3) and the definition of reaction affinity.
