/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourDisplacementAugmentation

/-!
For the face omitting vertex zero, pushforward moves the source's two signed pairs to
vertices 1 and 2. The displacement rebase and its signed vertex-vector image give the
same pairs, with the two direction labels kept separate.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourDisplacementAugmentationTest

private abbrev Edge := ⦋1⦌
private abbrev Triangle := ⦋2⦌
private abbrev face : Edge ⟶ Triangle := SimplexCategory.δ 0
private abbrev EdgeD := (Fin 1 × Bool) →₀ ℤ
private abbrev TriangleV := (Fin 3 × Bool) →₀ ℤ

private def displacement : EdgeD :=
  Finsupp.single (0, false) 3 + Finsupp.single (0, true) (-2)

private def expected : TriangleV :=
  (Finsupp.single (2, false) 3 - Finsupp.single (1, false) 3) +
    (Finsupp.single (2, true) (-2) - Finsupp.single (1, true) (-2))

private abbrev push := Finsupp.lmapDomain ℤ ℤ
  (fun p : Fin 2 × Bool ↦ (face.toOrderHom p.1, p.2))

private theorem push_value :
    push (displacementToVertex ℤ Bool Edge displacement) = expected := by
  rw [displacement, map_add, map_add,
    displacementToVertex_single ℤ Bool Edge 0 false 3,
    displacementToVertex_single ℤ Bool Edge 0 true (-2)]
  simp only [map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

private theorem rebase_value :
    displacementToVertex ℤ Bool Triangle (rebaseLinear ℤ Bool face displacement) = expected := by
  have h (i : Bool) (a : ℤ) : rebaseLinear ℤ Bool face (Finsupp.single ((0 : Fin 1), i) a) =
      Finsupp.single ((1 : Fin 2), i) a - Finsupp.single ((0 : Fin 2), i) a := by
    rw [rebaseLinear, Finsupp.linearCombination_single]
    change a • (Finsupp.single ((1 : Fin 2), i) 1 - Finsupp.single ((0 : Fin 2), i) 1) = _
    rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [displacement, map_add, h, map_sub]
  rw [displacementToVertex_single ℤ Bool Triangle 1 false 3,
    displacementToVertex_single ℤ Bool Triangle 0 false 3,
    displacementToVertex_single ℤ Bool Triangle 1 true (-2),
    displacementToVertex_single ℤ Bool Triangle 0 true (-2)]
  simp only [sub_sub_sub_cancel_right]
  rfl

example : displacementToVertex ℤ Bool Triangle (rebaseLinear ℤ Bool face displacement) =
    push (displacementToVertex ℤ Bool Edge displacement) :=
  LinearMap.congr_fun (displacementToVertex_comp_rebaseLinear ℤ Bool face) displacement

example : push (displacementToVertex ℤ Bool Edge displacement) (1, false) = -3 ∧
    push (displacementToVertex ℤ Bool Edge displacement) (2, true) = -2 := by
  rw [push_value]
  simp [expected]

example : displacementToVertex ℤ Bool Triangle (rebaseLinear ℤ Bool face displacement)
      (2, false) = 3 ∧
    displacementToVertex ℤ Bool Triangle (rebaseLinear ℤ Bool face displacement)
      (1, true) = 2 := by
  rw [rebase_value]
  simp [expected]

example : push (displacementToVertex ℤ Bool Edge displacement) (0, false) = 0 := by
  rw [push_value]
  simp [expected]

private def balanced : LinearMap.ker (vertexAugmentation ℤ Bool Triangle) :=
  ⟨expected, by
    apply LinearMap.mem_ker.mpr
    rw [expected, map_add, map_sub, map_sub, vertexAugmentation]
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sub_self, add_zero]⟩

example : (displacementAugmentationEquiv ℤ Bool Triangle).symm balanced (0, false) = -3 ∧
    (displacementAugmentationEquiv ℤ Bool Triangle).symm balanced (1, true) = -2 := by
  rw [displacementAugmentationEquiv_symm_apply ℤ Bool Triangle balanced 0 false,
    displacementAugmentationEquiv_symm_apply ℤ Bool Triangle balanced 1 true]
  change expected (1, false) = -3 ∧ expected (2, true) = -2
  simp [expected]

example : (displacementAugmentationEquiv ℤ Bool Triangle
      (rebaseLinear ℤ Bool face displacement)).val = balanced.val := rebase_value

private def vertexInput : TriangleV :=
  (Finsupp.single (1, false) 2 + Finsupp.single (2, false) 3 - Finsupp.single (0, false) 5) +
    (Finsupp.single (1, true) (-9) + Finsupp.single (2, true) 2 + Finsupp.single (0, true) 7)

private def balancedAtZero : LinearMap.ker (vertexAugmentation ℤ Bool Triangle) :=
  ⟨vertexInput, by
    apply LinearMap.mem_ker.mpr
    ext i
    rw [vertexAugmentation_apply ℤ Bool Triangle, Fin.sum_univ_three]
    cases i <;> simp [vertexInput]⟩

private def successors : (Fin 2 × Bool) →₀ ℤ :=
  (Finsupp.single (0, false) 2 + Finsupp.single (1, false) 3) +
    (Finsupp.single (0, true) (-9) + Finsupp.single (1, true) 2)

private theorem inverse_balancedAtZero :
    (displacementAugmentationEquiv ℤ Bool Triangle).symm balancedAtZero = successors := by
  ext ⟨b, i⟩
  rw [displacementAugmentationEquiv_symm_apply ℤ Bool Triangle balancedAtZero b i]
  change vertexInput (b.succ, i) = successors (b, i)
  fin_cases b <;> cases i <;> simp [vertexInput, successors]

example : vertexInput (0, false) = -5 ∧ vertexInput (0, true) = 7 := by
  simp [vertexInput]

example :
    let restored := (displacementAugmentationEquiv ℤ Bool Triangle
      ((displacementAugmentationEquiv ℤ Bool Triangle).symm balancedAtZero)).val
    restored (0, false) = -5 ∧ restored (0, true) = 7 := by
  dsimp only
  simp only [displacementAugmentationEquiv_apply ℤ Bool Triangle]
  rw [inverse_balancedAtZero]
  simp only [successors, map_add]
  rw [displacementToVertex_single ℤ Bool Triangle 0 false 2,
    displacementToVertex_single ℤ Bool Triangle 1 false 3,
    displacementToVertex_single ℤ Bool Triangle 0 true (-9),
    displacementToVertex_single ℤ Bool Triangle 1 true 2]
  simp

end PairwiseNeighbourDisplacementAugmentationTest
