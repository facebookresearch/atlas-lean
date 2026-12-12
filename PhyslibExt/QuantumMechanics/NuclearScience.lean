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

A `Nuclide` records the proton and neutron counts of a nucleus. Its mass number, the isotope
relation, its mass defect, binding energy and binding energy per nucleon are defined from these
counts and the free nucleon masses. Separately, the mean volume activity concentration of a
region is its total activity divided by its volume.

## ii. Key results

- `PhyslibExt.NuclearScience.Nuclide.massNumber`: the mass number `A = Z + N`.
- `PhyslibExt.NuclearScience.Nuclide.massDefect`: the mass defect `Δm = Z mp + N mn - M`,
  with the binding energy and the binding energy per nucleon built on it.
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

/-- **Composition of a nucleus.**
The composition `ᴬ_Z X` of a nucleus: its atomic number `Z`, the positive number of protons,
which names the element `X`, and its neutron number `N`. Only these two counts are recorded,
so nuclear excitation states are not distinguished.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.1, equations (10.1) and (10.2), for the atomic number, neutron number, mass number and the
notation `ᴬ_Z X`: https://openstax.org/books/university-physics-volume-3/pages/10-1-properties-of-nuclei -/
structure Nuclide where
  /-- The atomic number `Z`, the number of protons. -/
  atomicNumber : ℕ
  /-- The neutron number `N`. -/
  neutronNumber : ℕ
  /-- A nucleus of a chemical element has at least one proton. -/
  atomicNumber_pos : 0 < atomicNumber

namespace Nuclide

/-- **Nuclide notation and nucleon bookkeeping.**
For a nuclide `ᴬ_Z X` with atomic number `Z`, the positive count of its protons, which names the
element `X`, and neutron number `N`, the nonnegative count of its neutrons, the mass number is
the count `A = Z + N` of its nucleons: a count, not the measured mass in atomic mass units.
Distinct isotopes of one element share `Z` and differ in `N` (`AreIsotopes`); for example,
carbon-12 and carbon-13 have `Z = 6` with `N = 6` and `N = 7` respectively. Only `Z` and `N` are
recorded, so nuclear excitation states are not distinguished.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.1, equations (10.1) and (10.2) and the passage on isotopes:
https://openstax.org/books/university-physics-volume-3/pages/10-1-properties-of-nuclei -/
def massNumber (X : Nuclide) : ℕ := X.atomicNumber + X.neutronNumber

/-- Two nuclides are distinct isotopes of one element: they have the same atomic number `Z`
and different neutron numbers `N`.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.1, on isotopes. -/
def AreIsotopes (X Y : Nuclide) : Prop :=
  X.atomicNumber = Y.atomicNumber ∧ X.neutronNumber ≠ Y.neutronNumber

/-!
## B. Mass defect and binding energy
-/

/-- **Mass defect and nuclear binding energy.**
For free proton and neutron rest masses `mp`, `mn` and the rest mass `M` of the bare nucleus in
its ground state, the mass defect of a nuclide with `Z` protons and `N` neutrons is
`Δm = Z mp + N mn - M`. The reference is the same nucleons at rest and infinitely separated;
using the mass of a neutral atom for `M` would also count its electrons. With `c` the speed of
light, the binding energy is `B = Δm c²` (`bindingEnergy`) and the binding energy per nucleon is
`b = B / A` for the mass number `A` (`bindingEnergyPerNucleon`), an average rather than the
energy needed to remove a particular nucleon.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.2, equations (10.4)–(10.6), which write the neutron count as `A - Z`:
https://openstax.org/books/university-physics-volume-3/pages/10-2-nuclear-binding-energy -/
def massDefect (X : Nuclide) (mp mn M : ℝ) : ℝ :=
  X.atomicNumber * mp + X.neutronNumber * mn - M

/-- **Nuclear binding energy.**
The binding energy `B = Δm c²` of a nuclide, where `Δm` is its mass defect for free nucleon
masses `mp`, `mn`, bare ground-state nuclear mass `M`, and `c` is the speed of light.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.2, equation (10.5). -/
def bindingEnergy (X : Nuclide) (mp mn M c : ℝ) : ℝ :=
  X.massDefect mp mn M * c ^ 2

/-- **Binding energy per nucleon.**
The mean binding energy per nucleon `b = B / A` of a nuclide with mass number `A`. It is an
average, not the energy needed to remove a particular nucleon.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.2, equation (10.6). -/
noncomputable def bindingEnergyPerNucleon (X : Nuclide) (mp mn M c : ℝ) : ℝ :=
  X.bindingEnergy mp mn M c / X.massNumber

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
