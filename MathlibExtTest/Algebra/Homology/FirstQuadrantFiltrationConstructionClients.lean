/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltration

/-!
# The complete filtration packages canonical partial-total stages

The five structural cases retain their mathematical scope in the canonical stage model:
zero bottom and negative cuts, the ordinary stage at a nonnegative cut, the identity top
inclusion, and compatible transition maps. Concrete coordinates and signed connecting maps
are tested in the companion value client.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

example : (horizontalCompleteTotalFiltration K).diagram.obj (⊥ : EInt) =
    (0 : ChainComplex C ℕ) := by
  change K.partialTotalEIntFiltration.obj ⊥ = _
  exact K.partialTotalEIntFiltration_obj_bot

example : (horizontalCompleteTotalFiltration K).diagram.obj ((-1 : ℤ) : EInt) =
    (0 : ChainComplex C ℕ) := by
  change CategoryTheory.Functor.nonnegativeIntObj K.partialTotalFunctor (-1) = 0
  rw [CategoryTheory.Functor.nonnegativeIntObj, if_neg (by decide)]

example (a : ℤ) (ha : 0 ≤ a) :
    (horizontalCompleteTotalFiltration K).diagram.obj (a : EInt) = K.partialTotal a.toNat := by
  change CategoryTheory.Functor.nonnegativeIntObj K.partialTotalFunctor a = _
  rw [CategoryTheory.Functor.nonnegativeIntObj, if_pos ha]
  exact K.partialTotalFunctor_obj a.toNat

example : (horizontalCompleteTotalFiltration K).ι.app (⊤ : EInt) =
    𝟙 (K.total (ComplexShape.down ℕ)) := by
  rw [horizontalCompleteTotalFiltration_ι_app]
  unfold horizontalCompleteFilteredTotalToTotal
  have hid : homOfLE (show (⊤ : EInt) ≤ ⊤ from le_top) = 𝟙 (⊤ : EInt) :=
    Subsingleton.elim _ _
  rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

example {i j : EInt} (h : i ≤ j) :
    (horizontalCompleteTotalFiltration K).diagram.map (homOfLE h) ≫
        (horizontalCompleteTotalFiltration K).ι.app j =
      (horizontalCompleteTotalFiltration K).ι.app i :=
  horizontalCompleteFilteredTotalMap_toTotal K h

end
