/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DualRepairSets
import Mathlib.Algebra.Field.ZMod

/-! # Repair and failure of repair in the binary single-parity-check code -/

namespace Cslib.CodingTheory.DualRepairSetsTests

open LinearCode Matrix

private abbrev F := ZMod 2
private def H : Matrix (Fin 1) (Fin 3) F := !![1, 1, 1]
private abbrev R : Finset (Fin 3) := {0, 1}

-- The three-coordinate check yields a single decoder for the last symbol from the first two.
example : ∃ w : R → F, ∀ x ∈ ofParityCheck H, x 2 = ∑ j : R, w j * x j := by
  apply ((repairSet_tfae (ofParityCheck H) 2 R (by decide)).out 2 3).mp
  refine ⟨![1, 1, 1], mem_dual.mpr ?_, by decide, ?_⟩
  · intro x hx
    exact congrFun (mem_ofParityCheck.mp hx) 0
  · intro j _
    fin_cases j <;> simp [R]

-- One coordinate is insufficient: 000 and 011 agree there but differ at the erasure. Hence
-- there is no dual check witnessing recovery from that singleton, even with a nonlinear decoder.
example : ¬ ∃ v ∈ dual (ofParityCheck H), v 2 ≠ 0 ∧
    Function.support v ⊆ insert 2 (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
  intro hv
  have h := ((repairSet_tfae (ofParityCheck H) 2 {0} (by decide)).out 2 1).mp hv
  have hm : ![0, 1, 1] ∈ ofParityCheck H := mem_ofParityCheck.mpr (by decide)
  have he := h 0 (Submodule.zero_mem _) _ hm (by simp)
  exact (by decide : (0 : F) ≠ 1) he

end Cslib.CodingTheory.DualRepairSetsTests
