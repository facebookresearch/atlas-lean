/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Nuclear composition, binding energy and volume activity concentration

Nucleon bookkeeping, mass defect and binding energy of a nuclide, and the mean volume activity
concentration of a region.

## i. Overview

A `Nuclide` records the proton and neutron counts of a nucleus; its mass number is the sum of
the two. `Nuclide.massDefectAndBindingEnergy` gives its mass defect, binding energy and binding
energy per nucleon from these counts, the free nucleon masses, the bare nuclear mass and the
speed of light. Separately, the mean volume activity concentration of a region is its total
activity divided by its volume.

## ii. Key results

- `PhyslibExt.NuclearScience.Nuclide`: the composition `ᴬ_Z X` of a nucleus.
- `PhyslibExt.NuclearScience.Nuclide.massDefectAndBindingEnergy`: `(Δm, B, b)`.
- `PhyslibExt.NuclearScience.meanVolumeActivityConcentration`: the regional mean `A / V`.

## iii. Table of contents

- A. Nuclide notation
- B. Mass defect and binding energy
- C. Volume activity concentration

## iv. References

- S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
  §§10.1–10.2.
- D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), *Nuclear Medicine
  Physics: A Handbook for Teachers and Students*, IAEA (2014), §17.2.4.
-/

namespace PhyslibExt.NuclearScience

/-!
## A. Nuclide notation
-/

/-- **Nuclide notation and nucleon bookkeeping.**
A nuclide `ᴬ_Z X` records the composition of a nucleus: its atomic number `Z`, the positive count
of its protons, which names the element `X`, and its neutron number `N`, the nonnegative count of
its neutrons. Its mass number is the positive count `A = Z + N` of its nucleons, a count rather
than the measured mass in atomic mass units. Distinct isotopes of one element are nuclides with
the same `Z` and different `N`; for example, carbon-12 and carbon-13 have `Z = 6` with `N = 6`
and `N = 7` respectively. Only `Z` and `N` are recorded, so nuclear excitation states are not
distinguished.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.1, equations (10.1) and (10.2) and the passage on isotopes:
https://openstax.org/books/university-physics-volume-3/pages/10-1-properties-of-nuclei -/
structure Nuclide where
  /-- The atomic number `Z`, the number of protons. -/
  atomicNumber : ℕ
  /-- The neutron number `N`. -/
  neutronNumber : ℕ
  /-- A nucleus of a chemical element has at least one proton. -/
  atomicNumber_pos : 0 < atomicNumber

namespace Nuclide

/-!
## B. Mass defect and binding energy
-/

/-- **Mass defect and nuclear binding energy.**
For a nuclide with `Z` protons and `N` neutrons, mass number `A = Z + N`, free proton and neutron
rest masses `mp`, `mn`, rest mass `M` of the bare nucleus in its ground state, and speed of light
`c`, the triple `(Δm, B, b)` of
- the mass defect `Δm = Z mp + N mn - M`,
- the binding energy `B = Δm c²`,
- the binding energy per nucleon `b = B / A`.

The reference for `Δm` is the same nucleons at rest and infinitely separated; using the mass of
a neutral atom for `M` would also count its electrons. The mean `b` is not the energy needed to
remove a particular nucleon.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.2, equations (10.4)–(10.6), which write the neutron count as `A - Z`:
https://openstax.org/books/university-physics-volume-3/pages/10-2-nuclear-binding-energy -/
noncomputable def massDefectAndBindingEnergy (X : Nuclide) (mp mn M c : ℝ) : ℝ × ℝ × ℝ :=
  let Δm := X.atomicNumber * mp + X.neutronNumber * mn - M
  let B := Δm * c ^ 2
  (Δm, B, B / (X.atomicNumber + X.neutronNumber : ℕ))

end Nuclide

/-!
## C. Volume activity concentration
-/

/-- **Volume activity concentration.**
The mean volume activity concentration `c̄ = A / V` of a region of volume `V > 0` holding total
activity `A ≥ 0` at a given time: a regional mean, not necessarily the concentration at each
point of the region. With `A` in becquerels and `V` in cubic metres its unit is `Bq/m³`.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), *Nuclear Medicine
Physics: A Handbook for Teachers and Students*, IAEA (2014), §17.2.4, entry on radiotracer
concentration as activity per unit volume within a region:
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
noncomputable def meanVolumeActivityConcentration (A V : ℝ) : ℝ := A / V

end PhyslibExt.NuclearScience
