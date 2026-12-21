# Gaussian Network Stretching Free Energy Wanted

Gaussian stretching energies at positive Boltzmann constant `k` and absolute temperature
`T`. Each stretch vector has three strictly positive real principal stretches. The two models
measure these stretches from different reference states.

For the dry unstressed reference, `N > 0` is the effective chain density per unit dry volume.
The volume ratio `J` (the determinant of the deformation gradient) is the product of the
three principal stretches. The affine stretching energy per unit dry volume is
`W(N, λ) = (N * k * T / 2) * (∑ᵢ λᵢ^2 - 3 - 2 * log J)`. At every positive volume ratio `J`,
setting all three stretches to `J^(1/3)` gives
`W(N, λ) = (3 / 2) * N * k * T * (J^(2/3) - 1 - (2 / 3) * log J)`.

For the preparation reference of a monodisperse network, `ν > 0` is the strand number
concentration and the perfect phantom model has junction functionality `f > 2`. The affine
modulus is `Gaff = k * T * ν` and the perfect phantom modulus is
`Gph = k * T * ν * (1 - 2 / f)`. Using either modulus `G`, the corresponding elastic free
energy density is `G * ∑ᵢ ((λᵢ^2 - 1) / 2)` for stretches from the preparation state.
The positivity assumptions on `k` and `T` are physical domain conditions; the equations do
not use their proofs.

## Sources

- W. Hong, X. Zhao, J. Zhou, and Z. Suo, “A theory of coupled diffusion and large deformation in polymeric gels”, *Journal of the Mechanics and Physics of Solids* 56(5) (2008), 1779–1793, Section 3, Eq. (21), https://doi.org/10.1016/j.jmps.2007.11.010; S. Kolle et al., *Scientific Reports* 12 (2022), 11799, “Applying Flory–Rehner theory to PDMS gel swelling”, https://doi.org/10.1038/s41598-022-15553-4; S. Panyukov, *Polymers* 12(4) (2020), 767, Section 2, Eqs. (1) and (4), and Section 2.4, Eq. (23), https://doi.org/10.3390/polym12040767.
