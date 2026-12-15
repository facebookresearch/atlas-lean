/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LinearProgramEncodingSize
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the encoding sizes of integer equality-form linear programs -/

namespace MathlibExtTest.Geometry.LinearProgramEncodingSize

open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry.LinearProgram
open scoped Matrix

private theorem detMax_eq_of_bound_and_witness {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ) (d : ℕ)
    (hbound : ∀ (k : Fin (min m n + 1)) (r : Fin k ↪ Fin m) (s : Fin k ↪ Fin n),
      (A.submatrix r s).det.natAbs ≤ d)
    (k : Fin (min m n + 1)) (r : Fin k ↪ Fin m) (s : Fin k ↪ Fin n)
    (hwitness : (A.submatrix r s).det.natAbs = d) :
    (encodingSizes hm hn A b c).detMax = d := by
  apply le_antisymm ((encodingSizes_detMax_le_iff hm hn A b c).2 hbound)
  rw [← hwitness]
  exact (encodingSizes_detMax_le_iff hm hn A b c).1 le_rfl k r s

-- In the all-zero 1×1 instance, the only nonzero determinant is the empty one.
example :
    let s := encodingSizes (m := 1) (n := 1) (by decide) (by decide) 0 0 0
    s.detMax = 1 ∧ s.inputSize = 3 ∧ s.L = 6 := by
  have hd : (encodingSizes (m := 1) (n := 1) (by decide) (by decide) 0 0 0).detMax = 1 := by
    refine detMax_eq_of_bound_and_witness (by decide) (by decide) 0 0 0 1 ?_ 0
      (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin 1)
      (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin 1) ?_
    · intro k r s
      fin_cases k
      · simp
      · rw [Matrix.det_fin_one]
        simp
    · simp
  have hb : (encodingSizes (m := 1) (n := 1) (by decide) (by decide) 0 0 0).bMax = 0 :=
    Nat.eq_zero_of_le_zero ((encodingSizes_bMax_le_iff (by decide) (by decide) 0 0 0).2 (by simp))
  have hc : (encodingSizes (m := 1) (n := 1) (by decide) (by decide) 0 0 0).cMax = 0 :=
    Nat.eq_zero_of_le_zero ((encodingSizes_cMax_le_iff (by decide) (by decide) 0 0 0).2 (by simp))
  obtain ⟨hA, hB, hC⟩ := encodingSizes_entrySizes (m := 1) (n := 1) (by decide) (by decide) 0 0 0
  obtain ⟨hsize, hL⟩ := encodingSizes_measures (m := 1) (n := 1) (by decide) (by decide) 0 0 0
  refine ⟨hd, ?_, ?_⟩
  · rw [hsize, hA, hB, hC]
    decide
  · rw [hL, hd, hb, hc]
    decide

private def rectangularA : Matrix (Fin 2) (Fin 3) ℤ := !![0, 4, 3; 0, -1, -4]
private def rectangularB : Fin 2 → ℤ := ![-4, 0]
private def rectangularC : Fin 3 → ℤ := ![1, -3, 0]

-- The two nonzero columns have determinant −13. All other two-column choices
-- give zero, up to the order of the two rows and columns. Single entries have magnitude ≤ 4.
private theorem rectangular_detMax :
    (encodingSizes (by decide) (by decide) rectangularA rectangularB rectangularC).detMax = 13 := by
  have hentry : ∀ i j, (rectangularA i j).natAbs ≤ 13 := by decide
  have htwo : ∀ i i' j j', (rectangularA i j * rectangularA i' j' -
      rectangularA i j' * rectangularA i' j).natAbs ≤ 13 := by decide
  refine detMax_eq_of_bound_and_witness (by decide) (by decide) rectangularA rectangularB
    rectangularC 13 ?_ 2 (Function.Embedding.refl _) ⟨Fin.succ, Fin.succ_injective _⟩ ?_
  · intro k r s
    fin_cases k
    · simp
    · rw [Matrix.det_fin_one]
      exact hentry _ _
    · rw [Matrix.det_fin_two]
      exact htwo _ _ _ _
  · rw [Matrix.det_fin_two]
    decide

-- Matrix entry sizes: (1+4+3)+(1+2+4)=15; vector sizes: 4+1=5 and 2+3+1=6.
-- The maxima are 13, 4, and 3, so L = 5+4+3+2+3 = 17, not the entry total 26.
example :
    let s := encodingSizes (by decide) (by decide) rectangularA rectangularB rectangularC
    s.sizeA = 15 ∧ s.sizeB = 5 ∧ s.sizeC = 6 ∧ s.detMax = 13 ∧
      s.bMax = 4 ∧ s.cMax = 3 ∧ s.inputSize = 26 ∧ s.L = 17 := by
  have hb : (encodingSizes (by decide) (by decide) rectangularA rectangularB rectangularC).bMax = 4 := by
    apply le_antisymm
    · exact (encodingSizes_bMax_le_iff (by decide) (by decide) rectangularA rectangularB rectangularC).2
        (by decide)
    · exact (encodingSizes_bMax_le_iff (by decide) (by decide) rectangularA rectangularB rectangularC).1
        le_rfl 0
  have hc : (encodingSizes (by decide) (by decide) rectangularA rectangularB rectangularC).cMax = 3 := by
    apply le_antisymm
    · exact (encodingSizes_cMax_le_iff (by decide) (by decide) rectangularA rectangularB rectangularC).2
        (by decide)
    · exact (encodingSizes_cMax_le_iff (by decide) (by decide) rectangularA rectangularB rectangularC).1
        le_rfl 1
  obtain ⟨hA, hB, hC⟩ := encodingSizes_entrySizes (by decide) (by decide) rectangularA rectangularB rectangularC
  obtain ⟨hsize, hL⟩ := encodingSizes_measures (by decide) (by decide) rectangularA rectangularB rectangularC
  dsimp only
  rw [hsize, hL, rectangular_detMax, hb, hc, hA, hB, hC]
  decide

-- Each entry of the 1×1 all-ones instance needs one sign bit and one magnitude bit.
-- This is the example where L = 8 exceeds the entry total of 6.
example :
    let s := encodingSizes (m := 1) (n := 1) (by decide) (by decide) !![1] ![1] ![1]
    s.inputSize = 6 ∧ s.L = 8 := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := !![1]
  let v : Fin 1 → ℤ := ![1]
  have hd : (encodingSizes (by decide) (by decide) A v v).detMax = 1 := by
    refine detMax_eq_of_bound_and_witness (by decide) (by decide) A v v 1 ?_ 1
      (Function.Embedding.refl _) (Function.Embedding.refl _) ?_
    · intro k r s
      fin_cases k
      · simp
      · rw [Matrix.det_fin_one]
        have he : ∀ i j, (A i j).natAbs ≤ 1 := by decide
        exact he _ _
    · rw [Matrix.det_fin_one]
      decide
  have hb : (encodingSizes (by decide) (by decide) A v v).bMax = 1 :=
    le_antisymm ((encodingSizes_bMax_le_iff (by decide) (by decide) A v v).2 (by decide))
      ((encodingSizes_bMax_le_iff (by decide) (by decide) A v v).1 le_rfl 0)
  have hc : (encodingSizes (by decide) (by decide) A v v).cMax = 1 :=
    le_antisymm ((encodingSizes_cMax_le_iff (by decide) (by decide) A v v).2 (by decide))
      ((encodingSizes_cMax_le_iff (by decide) (by decide) A v v).1 le_rfl 0)
  obtain ⟨hA, hB, hC⟩ := encodingSizes_entrySizes (by decide) (by decide) A v v
  obtain ⟨hsize, hL⟩ := encodingSizes_measures (by decide) (by decide) A v v
  change (encodingSizes (by decide) (by decide) A v v).inputSize = 6 ∧
    (encodingSizes (by decide) (by decide) A v v).L = 8
  rw [hsize, hL, hd, hb, hc, hA, hB, hC]
  decide

-- A client of the existing LinearProgram API: x = 1 is feasible, x = 0 is not,
-- and the maximized objective at x = 1 is −1. The equality is x = 1, not x ≤ 1.
example :
    let s := encodingSizes (m := 1) (n := 1) (by decide) (by decide) !![1] ![1] ![1]
    ![1] ∈ s.program.feasible ∧ ![0] ∉ s.program.feasible ∧ s.program.objective ![1] = -1 := by
  dsimp only
  rw [encodingSizes_mem_feasible_iff, encodingSizes_mem_feasible_iff, encodingSizes_objective]
  norm_num [Matrix.mulVec, dotProduct, funext_iff, Pi.le_def, Fin.forall_fin_one]

end MathlibExtTest.Geometry.LinearProgramEncodingSize
