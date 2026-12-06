/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.TensorCochainCoherence
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Tactic.NormNum

/-!
# The signed interchange of two nonzero degree shifts

All terms of the complex are the one-dimensional rational module and every differential is
zero. Starting at the raw (0,0) tensor, a left degree-one shift followed by a right degree-one
shift has value -1 at (1,1). Tensoring the two composite cochains directly has value +1.
The actual general tensor_comp_tensor theorem supplies the relation between those maps.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex CochainComplex
open scoped TensorProduct

namespace TensorCochainInterchangeValueTests

private abbrev qRing : Ring ℚ := (inferInstance : CommRing ℚ).toRing
private abbrev qCommSemiring : CommSemiring ℚ :=
  (inferInstance : CommRing ℚ).toCommSemiring
private abbrev qSemiring : Semiring ℚ :=
  (inferInstance : CommRing ℚ).toCommSemiring.toSemiring
attribute [local instance] qRing qCommSemiring qSemiring

private abbrev V := ModuleCat.of ℚ ℚ
private abbrev M := ModuleCat.{0} ℚ

private abbrev qLinear : CategoryTheory.Linear ℚ M := ModuleCat.instLinear
attribute [local instance] qLinear

private abbrev K : CochainComplex M ℤ where
  X _ := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private instance allTensorPairs :
    ∀ X Y : GradedObject ℤ M, GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

private abbrev step (n : ℤ) : HomComplex.Cochain K K n :=
  HomComplex.Cochain.mk (fun _ _ _ => 𝟙 V)

private lemma step_comp (m n : ℤ) :
    (step m).comp (step n) rfl = step (m + n) := by
  apply HomComplex.Cochain.ext
  intro p q h
  rw [HomComplex.Cochain.comp_v (step m) (step n) rfl p (p + m) q rfl (by omega)]
  simp only [step, HomComplex.Cochain.mk_v, HomComplex.Cochain.mk,
    HomComplex.Cochain.v, Category.id_comp]

private abbrev T := HomologicalComplex.tensorObj K K
private abbrev first : HomComplex.Cochain T T 1 :=
  HomComplex.Cochain.tensor (step 1) (step 0)
private abbrev second : HomComplex.Cochain T T 1 :=
  HomComplex.Cochain.tensor (step 0) (step 1)
private abbrev successive : HomComplex.Cochain T T 2 := first.comp second rfl
private abbrev direct : HomComplex.Cochain T T 2 :=
  HomComplex.Cochain.tensor ((step 1).comp (step 0) rfl)
    ((step 0).comp (step 1) rfl)

private abbrev i₀₀ := HomologicalComplex.ιTensorObj K K 0 0 0 rfl
private abbrev i₁₀ := HomologicalComplex.ιTensorObj K K 1 0 1 rfl
private abbrev i₁₁ := HomologicalComplex.ιTensorObj K K 1 1 2 rfl

private lemma tensor_step_ι (m n i j r s : ℤ) (hij : i + j = r)
    (hrs : r + (m + n) = s) :
    HomologicalComplex.ιTensorObj K K i j r hij ≫
        (HomComplex.Cochain.tensor (step m) (step n)).v r s hrs =
      (n * i).negOnePow •
        HomologicalComplex.ιTensorObj K K (i + m) (j + n) s (by omega) := by
  rw [HomComplex.Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
  simp only [step, HomComplex.Cochain.mk_v, HomComplex.Cochain.mk,
    HomComplex.Cochain.v, MonoidalCategory.id_tensorHom_id,
    Linear.units_smul_comp, Category.id_comp]

private lemma first_ι : i₀₀ ≫ first.v 0 1 rfl = i₁₀ := by
  have h := tensor_step_ι 1 0 0 0 0 1 rfl rfl
  change i₀₀ ≫ first.v 0 1 rfl = (0 : ℤ).negOnePow • i₁₀ at h
  simpa only [Int.negOnePow_zero, one_smul] using h

private lemma second_ι : i₁₀ ≫ second.v 1 2 rfl = -i₁₁ := by
  have h := tensor_step_ι 0 1 1 0 1 2 rfl rfl
  change i₁₀ ≫ second.v 1 2 rfl = (1 : ℤ).negOnePow • i₁₁ at h
  simpa only [Int.negOnePow_one, Units.smul_def, Units.val_neg,
    Units.val_one, neg_one_smul] using h

private lemma successive_ι : i₀₀ ≫ successive.v 0 2 rfl = -i₁₁ := by
  rw [HomComplex.Cochain.comp_v first second rfl 0 1 2 rfl rfl,
    ← Category.assoc, first_ι, second_ι]

private lemma direct_ι : i₀₀ ≫ direct.v 0 2 rfl = i₁₁ := by
  dsimp only [direct]
  rw [step_comp, step_comp]
  change i₀₀ ≫ (HomComplex.Cochain.tensor (step 1) (step 1)).v 0 2 rfl = i₁₁
  have h := tensor_step_ι 1 1 0 0 0 2 rfl rfl
  change i₀₀ ≫ (HomComplex.Cochain.tensor (step 1) (step 1)).v 0 2 rfl =
    (0 : ℤ).negOnePow • i₁₁ at h
  simpa only [Int.negOnePow_zero, one_smul] using h

private def multiply : V ⊗ V ⟶ V :=
  ModuleCat.ofHom (TensorProduct.lid ℚ ℚ).toLinearMap

private lemma multiply_tmul (a b : ℚ) : multiply.hom (a ⊗ₜ[ℚ] b) = a * b := by
  change (TensorProduct.lid ℚ ℚ) (a ⊗ₜ[ℚ] b) = a * b
  exact TensorProduct.lid_tmul b a

private def detector : T.X 2 ⟶ V :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor M) (c := ComplexShape.up ℤ)
    (fun i j _ => if i = 1 ∧ j = 1 then multiply else 0)

private lemma detector_ι : i₁₁ ≫ detector = multiply := by
  simp [detector, HomologicalComplex.ι_mapBifunctorDesc]

private def input : T.X 0 := i₀₀.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
private def probe (f : HomComplex.Cochain T T 2) : ℚ :=
  detector.hom ((f.v 0 2 rfl).hom input)

private lemma successive_value : probe successive = -1 := by
  have h : (i₀₀ ≫ successive.v 0 2 rfl) ≫ detector = -multiply := by
    rw [successive_ι, Preadditive.neg_comp, detector_ι]
  have hv := ConcreteCategory.congr_hom h ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply] at hv
  change probe successive = -multiply.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at hv
  exact hv.trans (by rw [multiply_tmul]; norm_num)

private lemma direct_value : probe direct = 1 := by
  have h : (i₀₀ ≫ direct.v 0 2 rfl) ≫ detector = multiply := by
    rw [direct_ι, detector_ι]
  have hv := ConcreteCategory.congr_hom h ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  simp only [ConcreteCategory.comp_apply] at hv
  change probe direct = multiply.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at hv
  exact hv.trans (by rw [multiply_tmul]; norm_num)

example : probe successive = -1 ∧ probe direct = 1 := ⟨successive_value, direct_value⟩

example : successive = (-1 : ℤˣ) • direct := by
  have h := HomComplex.Cochain.tensor_comp_tensor (step 1) (step 0) (step 0) (step 1)
  simpa only [one_mul, Int.negOnePow_one] using h

example : successive ≠ direct := by
  intro h
  have hv := congrArg probe h
  rw [successive_value, direct_value] at hv
  norm_num at hv

example : input ≠ 0 := by
  intro h
  have hv := direct_value
  change detector.hom ((direct.v 0 2 rfl).hom input) = 1 at hv
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

end TensorCochainInterchangeValueTests
