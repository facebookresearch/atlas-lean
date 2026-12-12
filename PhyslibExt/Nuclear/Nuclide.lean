/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic

/-!

# Nuclide notation and nucleon bookkeeping

Atomic number, neutron number, mass number, and the composition relation for distinct isotopes.

## i. Overview

A `Nuclide` records an atomic number `Z`, the positive number of protons, and a neutron number
`N`, a natural number. Its mass number `A` is the total number of nucleons, `A = Z + N`. The model
records nuclear composition only; it does not distinguish nuclear excitation states or attach a
measured mass to a nuclide. The notation ${}^A_Z X$ names the nuclide of element `X` with atomic
number `Z` and mass number `A`; the element is fixed by `Z`.

Two distinct isotopes have the same atomic number and different neutron numbers. Since their atomic
numbers agree, this is equivalent to having different mass numbers.

## ii. Key results

- `Nuclide.massNumber`: the mass number `A = Z + N`.
- `Nuclide.massNumber_pos`: every nuclide has positive mass number.
- `Nuclide.isDistinctIsotopeOf_iff_atomicNumber_eq_and_massNumber_ne`: two nuclides are distinct
  isotopes exactly when their atomic numbers agree and their mass numbers differ.

## iii. Table of contents

- A. Nuclides and mass number
- B. Distinct isotopes

## iv. References

- S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, §10.1, OpenStax (2016),
  equations (10.1) and (10.2).

-/

@[expose] public section

namespace PhyslibExt.Nuclear

/-!

## A. Nuclides and mass number

-/

/-- A nuclide described by its atomic number `Z`, the positive number of protons, and its neutron
number `N`. Both counts are natural numbers, so the neutron number is nonnegative. This composition
data does not distinguish nuclear excitation states.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, §10.1, equations (10.1)
and (10.2). -/
structure Nuclide where
  /-- The atomic number `Z`: the number of protons. -/
  atomicNumber : ℕ
  /-- The neutron number `N`: the number of neutrons. -/
  neutronNumber : ℕ
  /-- The atomic number is positive. -/
  atomicNumber_pos : 0 < atomicNumber
  deriving DecidableEq

/-- The mass number `A` of a nuclide: the total number of nucleons, `A = Z + N`. It is a count, not
a measured mass in atomic mass units.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, §10.1,
equation (10.1). -/
def Nuclide.massNumber (ν : Nuclide) : ℕ :=
  ν.atomicNumber + ν.neutronNumber

/-- The mass number of a nuclide is positive because its atomic number is positive. -/
lemma Nuclide.massNumber_pos (ν : Nuclide) : 0 < ν.massNumber :=
  Nat.add_pos_left ν.atomicNumber_pos ν.neutronNumber

/-!

## B. Distinct isotopes

-/

/-- Two nuclides are distinct isotopes when they have the same atomic number and different neutron
numbers.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, §10.1. -/
def Nuclide.IsDistinctIsotopeOf (ν₁ ν₂ : Nuclide) : Prop :=
  ν₁.atomicNumber = ν₂.atomicNumber ∧ ν₁.neutronNumber ≠ ν₂.neutronNumber

/-- Two nuclides are distinct isotopes exactly when they have the same atomic number and different
mass numbers. This equivalence is derived here from `A = Z + N`. -/
lemma Nuclide.isDistinctIsotopeOf_iff_atomicNumber_eq_and_massNumber_ne (ν₁ ν₂ : Nuclide) :
    ν₁.IsDistinctIsotopeOf ν₂ ↔
      ν₁.atomicNumber = ν₂.atomicNumber ∧ ν₁.massNumber ≠ ν₂.massNumber := by
  unfold IsDistinctIsotopeOf
  exact and_congr_right fun hZ => by simp [massNumber, hZ]

end PhyslibExt.Nuclear
