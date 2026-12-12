/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight

/-!
# Tests of the congruences modulo 16 and 8 for regular cubic partitions

These applications check the progression modulo 16 at index 15 and all nine
admissible odd residue classes modulo 20 at indices 23 through 39.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular
Cubic Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101,
Corollary 3, eqs. (76), (77).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight

open MetaMathlibExt

example : (16 : ℤ) ∣ regularCubicOverlinedCount 5 15 :=
  (regularCubicOverlinedCount_five_mod_sixteen_eight 1).1

example (j : Fin 9) : (8 : ℤ) ∣ regularCubicOverlinedCount 5 (23 + 2 * j.val) := by
  have hj : j.val + 1 ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  convert (regularCubicOverlinedCount_five_mod_sixteen_eight 1).2 (j.val + 1) hj using 1
  congr 1
  omega

end RegularCubicOverlinedRegularCubicOverlinedCountFiveModSixteenEight
end MathlibExtTest.Combinatorics.Enumerative.Partition
