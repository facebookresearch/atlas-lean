/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EntanglementBreakingOctahedron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix PauliMatrix CPTPMap
open scoped Matrix PauliMatrix
noncomputable section
namespace OctahedronExamples

private abbrev Q := Fin 2
private def K (i : Q) : Matrix Q Q ℂ := Matrix.single i i 1
private noncomputable def dephase : CPTPMap Q Q := CPTPMap.of_kraus_CPTPMap K (by
  simp only [K, conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [Matrix.sum_single_eq_diagonal]; exact Matrix.diagonal_one)

private lemma dephase_apply (A : Matrix Q Q ℂ) (i j : Q) :
    dephase.map A i j = if i=j then A i i else 0 := by
  change (MatrixMap.of_kraus K K A) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [MatrixMap.of_kraus, K, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single]
private def v : Fin 3 → ℝ := ![0, 0, 1]
private lemma unit_dephase : dephase.map 1 = 1 := by
  apply Matrix.ext; intro i j; simp [dephase_apply, Matrix.one_apply]
private lemma axes (j : Fin 3) : dephase.map (pauliMatrix (.inr j)) =
    (v j : ℂ) • pauliMatrix (.inr j) := by
  apply Matrix.ext; intro a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [dephase_apply, v, pauliMatrix, Matrix.smul_apply]
private lemma inside : ∑ i, |v i| ≤ 1 := by norm_num [v, Fin.sum_univ_three]

-- Complete Z dephasing is on the boundary. Its explicit POVM reduces to the Z measurement:
-- agreeing Z signs give the basis projector, and a flipped preparation sign has zero effect.
example : dephase.BreaksEntanglement ∧
    (octahedronPOVM v inside).mats (2,true,true) = (pauliAxisState 2 true).M ∧
    (octahedronPOVM v inside).mats (2,true,false) = 0 ∧
    ∀ ρ, (dephase ρ).M = ∑ l, ((octahedronPOVM v inside).measure ρ l : ℝ) •
      (pauliAxisState l.1 l.2.2).M := by
  refine ⟨(ruskai_octahedron dephase v unit_dephase axes).2 (by norm_num [v]), ?_, ?_,
    ruskai_measure_prepare dephase v unit_dephase axes inside⟩
  · norm_num [octahedronPOVM, v]
  · norm_num [octahedronPOVM, v]

-- A face point with three nonzero scalings. On the negative Y axis, the + measurement
-- prepares the − state: its off-diagonal entry is +i/2, not −i/2.
example :
    let w : Fin 3 → ℝ := ![1/3,-1/3,1/3]
    let hw : ∑ i, |w i| ≤ 1 := by norm_num [w, Fin.sum_univ_three]
    (octahedronPOVM w hw).mats (1,true,false) = (1/3 : ℝ) • (pauliAxisState 1 true).M ∧
    (octahedronPOVM w hw).mats (1,true,true) = 0 ∧
    (pauliAxisState 1 false).m 0 1 = Complex.I / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [octahedronPOVM]
  · norm_num [octahedronPOVM]
  · norm_num [pauliAxisState, MState.m, pauliMatrix, Matrix.one_apply, Complex.ext_iff]

-- The identity is a unital quantum channel but its signed scalings lie outside the octahedron.
example : ¬(CPTPMap.id (dIn := Q)).BreaksEntanglement := by
  intro h
  have hc := (ruskai_octahedron CPTPMap.id (fun _ ↦ 1) rfl (by intro j; simp)).1 h
  norm_num at hc

end OctahedronExamples
