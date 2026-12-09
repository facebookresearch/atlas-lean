# Fourier measure on the first Brillouin zone of the one-dimensional chain

**Fourier measure on the first Brillouin zone of the one-dimensional chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10).

`brillouinZoneMeasure a` is `(ENNReal.ofReal (a / (2 * Real.pi)) • volume).restrict
(Set.Icc (-Real.pi / a) (Real.pi / a))`. For `a > 0` this is the measure `(a/(2π)) dk`
restricted to the first Brillouin zone `[-π/a, π/a]`, which has total mass `1` and with
respect to which the discrete Fourier transform from `ℓ²(ℤ)` onto
`L²([-π/a, π/a], (a/(2π)) dk)` is unitary. For `a ≤ 0` the definition gives the zero measure
(`ENNReal.ofReal (a / (2 * Real.pi)) = 0`). The one-dimensional zone is stated directly as
`Set.Icc (-π/a) (π/a)`, since the repository's
`Crystallography.BravaisLattice.firstBrillouinZone` is the three-dimensional Wigner–Seitz
cell of the reciprocal lattice.
