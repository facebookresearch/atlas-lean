# Flux form of the Fick capillary model and its Henry's-law reduction

The Fick alveolar–capillary diffusion model (Bohr integration equation) for
constant pulmonary blood flow `Q > 0`, constant alveolar partial pressure `PA > 0`,
and uniform membrane diffusing capacity `DL > 0` is
`Q * C'(x) = DL * (PA - Ψ (C x))`, with `C(0) = Cv`, on normalized axial distance
`x ∈ [0, 1]` from venous entry `0` to arterial exit `1`. The mixed-venous content
`Cv ≥ 0` corresponds to tension `Pv < PA` through `Cv = Φ Pv`.

The strictly increasing C¹ dissociation law `Φ` is stated on an explicit pressure
domain `s` containing `Pv` and `PA`. The condition `LeftInvOn Ψ Φ s` makes `Ψ` its
inverse on `Φ '' s`; admissible content profiles take values in this image.
No differentiability of the inverse is required. The first equivalence states the
flux form of the model, with an actual derivative within `[0, 1]` at every point.

For physically dissolved inert gas, or a linearized uptake regime, Henry's law
`Φ p = β * p` on `s`, with constant blood solubility `β > 0`, gives exactly the
pressure equation `β * Q * P'(x) = DL * (PA - P x)` and `P(0) = Pv`, for pressure
profiles taking values in `s`. This is a characterization of the model and its
linear refinement; it asserts no existence or uniqueness of solutions.

## Sources

- J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981), 193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3; J. B. West, Respiratory Physiology: The Essentials, 9th ed., Lippincott Williams & Wilkins (2012), Chapter 3.
