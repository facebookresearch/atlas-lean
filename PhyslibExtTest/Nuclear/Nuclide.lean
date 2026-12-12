/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Nuclear.Nuclide
import Mathlib.Tactic.NormNum

/-!

# Tests for `PhyslibExt.Nuclear.Nuclide`

Carbon-12 and carbon-13 exercise mass-number bookkeeping and the distinct-isotope relation.

-/

@[expose] public section

namespace PhyslibExt.Nuclear.Nuclide.Test

/-- Carbon-12: six protons and six neutrons. -/
def carbon12 : Nuclide where
  atomicNumber := 6
  neutronNumber := 6
  atomicNumber_pos := by norm_num

/-- Carbon-13: six protons and seven neutrons. -/
def carbon13 : Nuclide where
  atomicNumber := 6
  neutronNumber := 7
  atomicNumber_pos := by norm_num

example : carbon12.massNumber = 12 := by
  norm_num [carbon12, Nuclide.massNumber]

example : carbon13.massNumber = 13 := by
  norm_num [carbon13, Nuclide.massNumber]

example : 0 < carbon12.massNumber :=
  carbon12.massNumber_pos

example : carbon12.IsDistinctIsotopeOf carbon13 := by
  norm_num [carbon12, carbon13, Nuclide.IsDistinctIsotopeOf]

example : carbon12.atomicNumber = carbon13.atomicNumber ∧
    carbon12.massNumber ≠ carbon13.massNumber :=
  (Nuclide.isDistinctIsotopeOf_iff_atomicNumber_eq_and_massNumber_ne carbon12 carbon13).mp (by
    norm_num [carbon12, carbon13, Nuclide.IsDistinctIsotopeOf])

end PhyslibExt.Nuclear.Nuclide.Test
