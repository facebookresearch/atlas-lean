/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.ChainGradedPairingHomologyAdapter
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
meta import Mathlib.Tactic.NormNum

/-!
# A nonzero right Leibniz term in odd left degree

The left integer complex has zero differential. The right integer complex has multiplication
by two from degree one to zero. The identity pairing into their tensor complex has a nonzero
right term in bidegree (1,1): its selected coordinate evaluates to 24. The differential of the
pairing evaluates to -24, so replacing the odd Leibniz sign by a positive sign is detected.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory

namespace MathlibExtTest.ChainGradedPairingSign
private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private def twice : V ⟶ V := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private abbrev L : ChainComplex C ℕ := { X := fun _ => V, d := fun _ _ => 0 }
private def R : ChainComplex C ℕ :=
  ChainComplex.of (fun _ => V) (fun n => if n = 0 then twice else 0)
    (fun n => by simp)
private abbrev B := HomologicalComplex.tensorObj L R
private abbrev P : HomologicalComplex.ChainGradedPairing L R B := 𝟙 B
private abbrev pure : (V ⊗ V : C) := TensorProduct.tmul ℤ (3 : ℤ) (4 : ℤ)
private def unitor : (V ⊗ V : C) ⟶ V := ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap
private def detector : B.X 1 ⟶ V :=
  HomologicalComplex.mapBifunctorDesc (K₁ := L) (K₂ := R)
    (F := curriedTensor C) (c := .down ℕ)
    (fun p q _ => if p = 1 ∧ q = 0 then unitor else 0)
private abbrev rightTerm : (V ⊗ V : C) ⟶ B.X 1 :=
  (𝟙 V ⊗ₘ twice) ≫ HomologicalComplex.ιTensorObj L R 1 0 1 rfl

private lemma detector_inclusion :
    HomologicalComplex.ιTensorObj L R 1 0 1 rfl ≫ detector = unitor := by
  rw [detector, HomologicalComplex.ι_mapBifunctorDesc]
  erw [if_pos (show (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 from ⟨rfl, rfl⟩)]

private lemma right_value : detector.hom (rightTerm.hom pure) = (24 : ℤ) := by
  have h := ConcreteCategory.congr_hom detector_inclusion ((𝟙 V ⊗ₘ twice).hom pure)
  have hmap : (𝟙 V ⊗ₘ twice).hom pure =
      ((3 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) * (4 : ℤ))) :=
    ModuleCat.MonoidalCategory.tensorHom_tmul (𝟙 V) twice (3 : ℤ) (4 : ℤ)
  calc
    detector.hom (rightTerm.hom pure) = unitor.hom ((𝟙 V ⊗ₘ twice).hom pure) := h
    _ = unitor.hom ((3 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) * (4 : ℤ))) :=
      congrArg unitor.hom hmap
    _ = 24 := by
      change (3 : ℤ) * ((2 : ℤ) * (4 : ℤ)) = (24 : ℤ)
      norm_num

private lemma signed_boundary : P.pair 1 1 ≫ B.d 2 1 = -rightTerm := by
  have h := P.pair_comp_d_of_eq 1 1 1 rfl
  have hR : R.d 1 0 = twice := by
    change ChainComplex.of.d (fun _ : ℕ => V)
      (fun n => if n = 0 then twice else 0) (0 + 1) 0 = twice
    rw [ChainComplex.of_d, if_pos rfl]
  erw [hR] at h
  simpa [P, L, rightTerm] using! h

example : detector.hom (rightTerm.hom pure) = (24 : ℤ) := right_value

example : detector.hom ((P.pair 1 1 ≫ B.d 2 1).hom pure) = (-24 : ℤ) := by
  rw [signed_boundary]
  change detector.hom (-(rightTerm.hom pure)) = (-24 : ℤ)
  rw [map_neg, right_value]

example : detector.hom ((P.pair 1 1 ≫ B.d 2 1).hom pure) ≠
    detector.hom (rightTerm.hom pure) := by
  rw [signed_boundary]
  change detector.hom (-(rightTerm.hom pure)) ≠ detector.hom (rightTerm.hom pure)
  rw [map_neg, right_value]
  norm_num

example : HomologicalComplex.ChainGradedPairing.HomologyDescentData P :=
  P.homologyDescentData

end MathlibExtTest.ChainGradedPairingSign
