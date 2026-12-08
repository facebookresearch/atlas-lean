# Nernst characterization of mass-balanced Gibbs–Donnan equilibrium

**Nernst characterization of mass-balanced Gibbs–Donnan equilibrium** (Waniewski,
Pietribiasi and Pstras 2021, Eqs. (3)–(4) and Eq. (34)). A configuration is a
mass-balanced Gibbs–Donnan equilibrium exactly when both compartments are
bulk-electroneutral, every permeating species satisfies the Nernst relation
`φ₁ - φ₂ = nernstPotential R T zᵢ F (c₁ i) (c₂ i)` (equivalently the Boltzmann ratio
`c₂ i / c₁ i = exp (-zᵢ F Δφ / (R T))` with `Δφ = φ₂ - φ₁`), and ion mass balance holds,
under the model setup conditions. The unrestricted (non-mass-balanced) equilibrium is the
instance `V₁ = V₂ = 1`, `M i = c₁ i + c₂ i`: mass balance then holds by `ring`, positivity
of `M` by `add_pos` from concentration positivity, and projecting the first conjunct
recovers `IsGibbsDonnanEquilibrium`.

## Sources

- J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan factors for multi-ion solutions with non-permeating charge on both sides of a permselective membrane", Scientific Reports 11 (2021), 22150, https://doi.org/10.1038/s41598-021-00899-y, Eqs. (1)–(4) and Eq. (34).
