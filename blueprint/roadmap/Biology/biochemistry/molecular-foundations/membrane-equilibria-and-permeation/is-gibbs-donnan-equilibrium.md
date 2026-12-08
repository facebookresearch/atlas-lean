# Two-compartment Gibbs–Donnan equilibrium

For `n` fully dissociated permeating ion
species with nonzero integer valences `z`, positive ideal concentrations `c₁`, `c₂` in the
two compartments, fixed non-permeating charge equivalents `Q₁`, `Q₂`, positive constants
`R, T, F`, per-species standard chemical potentials `μ₀` (common to both compartments) and
electric potentials `φ₁`, `φ₂`, the configuration is an equilibrium when the setup
conditions hold (`GibbsDonnanSetup`), both compartments are bulk-electroneutral
(`(∑ i, z i * c i) + Q = 0` in each) and every species has equal molar electrochemical
potential (`electrochemicalPotential`) across the membrane. The membrane potential is
`Δφ = φ₂ - φ₁`. Hydrostatic-pressure differences, solvent volume shifts, ion pairing and
active transport are neglected.

## Sources

- Waniewski, Pietribiasi and Pstras, Scientific Reports 11 (2021), 22150, "The Gibbs–Donnan theory for multi-ion solutions", Eqs. (1)–(4).
