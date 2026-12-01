/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.TensorComponentProjection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.TensorProduct.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Two nonzero tensor antidiagonal coordinates

A zero-differential integer chain complex has two tensor summands in degree one.
A point with `2 ⊗ 3` in each summand has value six under each selected projection
and the integer tensor unitor. The other summand is genuinely annihilated by each
projection, while the combined total point is nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory

namespace MathlibExtTest.TensorComponentProjection

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev K : ChainComplex C ℕ := { X := fun _ => V, d := fun _ _ => 0 }
private abbrev pure : (V ⊗ V : C) := TensorProduct.tmul ℤ (2 : ℤ) (3 : ℤ)
private abbrev total := (HomologicalComplex.tensorObj K K).X 1
private abbrev i10 := ιTensorObj K K 1 0 1 rfl
private abbrev i01 := ιTensorObj K K 0 1 1 rfl
private abbrev first := tensorComponentProjection K K 1 0
private abbrev second := tensorComponentProjection K K 0 1
private def point : total := i10.hom pure + i01.hom pure
private def detector : (V ⊗ V : C) ⟶ V :=
  ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap

private lemma detector_pure : detector.hom pure = (6 : ℤ) := by
  change TensorProduct.lid ℤ ℤ (TensorProduct.tmul ℤ (2 : ℤ) (3 : ℤ)) = 6
  simp

private lemma first_selected : first.hom (i10.hom pure) = pure := by
  have h := ConcreteCategory.congr_hom (tensorComponentProjection_ι K K 1 0) pure
  exact h

private lemma first_other : first.hom (i01.hom pure) = 0 := by
  have h := ConcreteCategory.congr_hom
    (tensorComponentProjection_other K K 1 0 0 1 rfl (Or.inl Nat.zero_ne_one)) pure
  exact h

private lemma second_selected : second.hom (i01.hom pure) = pure := by
  have h := ConcreteCategory.congr_hom (tensorComponentProjection_ι K K 0 1) pure
  exact h

private lemma second_other : second.hom (i10.hom pure) = 0 := by
  have h := ConcreteCategory.congr_hom
    (tensorComponentProjection_other K K 0 1 1 0 rfl (Or.inr Nat.zero_ne_one)) pure
  exact h

private lemma first_point : first.hom point = pure := by
  change first.hom (i10.hom pure + i01.hom pure) = pure
  rw [map_add, first_selected, first_other, add_zero]

private lemma second_point : second.hom point = pure := by
  change second.hom (i10.hom pure + i01.hom pure) = pure
  rw [map_add, second_other, second_selected, zero_add]

example : detector.hom (first.hom point) = (6 : ℤ) := by
  rw [first_point, detector_pure]

example : detector.hom (second.hom point) = (6 : ℤ) := by
  rw [second_point, detector_pure]

example : first.hom (i01.hom pure) = 0 := first_other

example : second.hom (i10.hom pure) = 0 := second_other

example : point ≠ 0 := by
  intro h
  have hh := congrArg (fun x : total => detector.hom (first.hom x)) h
  rw [first_point, detector_pure, map_zero, map_zero] at hh
  norm_num at hh

end MathlibExtTest.TensorComponentProjection
