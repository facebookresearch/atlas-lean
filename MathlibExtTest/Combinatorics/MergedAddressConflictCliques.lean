/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MergedAddressConflictCliques
import Mathlib.Tactic

/-! # Reconstructing two tables from merged collision reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionaries and hash collisions, pp. 66–67. Vadhan studies dictionary hashing and collisions. The unnamed two-table observation, maximal-fiber characterization and orientation freedom are proved here. -/

open MathlibExt.Combinatorics.MergedAddressConflictCliques
namespace MergedAddressConflictCliquesTest
-- Different row and column coordinates can never collide in the merged report.
example : ¬clique id id (Finset.univ : Finset Bool) := by
  intro h; have e := h true (Finset.mem_univ _) false (Finset.mem_univ _)
  simp at e
end MergedAddressConflictCliquesTest
