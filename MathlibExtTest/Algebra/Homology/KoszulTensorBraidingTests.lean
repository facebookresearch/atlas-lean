/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KoszulTensorBraiding
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Prod

/-!
# The odd Koszul cell on two distinct integer vectors

Every cochain degree contains ℤ×ℤ with zero differential. At bidegree
(1,1), the actual tensor-complex braiding sends (1,0)⊗(0,1) to the
negative reversed tensor. A coordinate supported on this cell reads zero
before interchange and minus one afterwards. Involutivity is checked for
natural chain degrees and integer cochain degrees; the latter sign
symmetry is earned from multiplication of integers.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace KoszulTensorBraidingTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev M : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ :=
  (zeroDifferentialFunctor (C := C) c).obj (fun _ => M)

private abbrev T : HomologicalComplex₂ C c c :=
  (((curriedTensor C).mapBifunctorHomologicalComplex c c).obj K).obj K

private def tensorCoordinate : ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ))

private lemma coordinate_tmul (v w : ℤ × ℤ) :
    tensorCoordinate (v ⊗ₜ[ℤ] w) = v.2 * w.1 := by
  simp [tensorCoordinate, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]

private def leg (i j : ℤ) (_h : ComplexShape.π c c c (i, j) = 2) :
    (T.X i).X j ⟶ Z :=
  if i = 1 ∧ j = 1 then ModuleCat.ofHom tensorCoordinate else 0

private def detector : (tensorObj K K).X 2 ⟶ Z :=
  T.totalDesc (c₁₂ := c) (i₁₂ := 2) leg

private abbrev inclusion : M ⊗ M ⟶ (tensorObj K K).X 2 :=
  ιTensorObj K K 1 1 2 (by rfl)

private lemma inclusion_detector : inclusion ≫ detector = ModuleCat.ofHom tensorCoordinate := by
  change T.ιTotal c 1 1 2 (by rfl) ≫ T.totalDesc leg = ModuleCat.ofHom tensorCoordinate
  simpa only [leg, and_self, ite_true] using T.ι_totalDesc leg 1 1 (by rfl)

private lemma odd_cell :
    inclusion ≫ (koszulTensorBraidingIso K K).hom.f 2 =
      -((β_ M M).hom ≫ inclusion) := by
  have h := ιTensorObj_koszulTensorBraidingIso_hom K K (1 : ℤ) 1 2 (by rfl)
  have hs : c.σ c c 1 1 = (-1 : ℤˣ) := rfl
  rw [hs] at h
  simpa only [Units.neg_smul, one_smul] using h

private lemma braid_tmul (v w : ℤ × ℤ) :
    (β_ M M).hom.hom (v ⊗ₜ[ℤ] w) = w ⊗ₜ[ℤ] v := rfl

private def v : ℤ × ℤ := (1, 0)
private def w : ℤ × ℤ := (0, 1)
private def input : (tensorObj K K).X 2 := inclusion.hom (v ⊗ₜ[ℤ] w)

private lemma input_value : detector.hom input = 0 := by
  have h := congrArg (fun f : M ⊗ M ⟶ Z => f.hom (v ⊗ₜ[ℤ] w)) inclusion_detector
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (coordinate_tmul v w)

private lemma braided_value :
    detector.hom (((koszulTensorBraidingIso K K).hom.f 2).hom input) = -1 := by
  have h : inclusion ≫ (koszulTensorBraidingIso K K).hom.f 2 ≫ detector =
      -((β_ M M).hom ≫ ModuleCat.ofHom tensorCoordinate) := by
    rw [← Category.assoc, odd_cell, Preadditive.neg_comp, Category.assoc,
      inclusion_detector]
  have hv := congrArg (fun f : M ⊗ M ⟶ Z => f.hom (v ⊗ₜ[ℤ] w)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply] at hv
  rw [braid_tmul, coordinate_tmul] at hv
  exact hv

example : inclusion ≫ (koszulTensorBraidingIso K K).hom.f 2 =
    -((β_ M M).hom ≫ inclusion) := odd_cell

example : detector.hom input = 0 := input_value

example : detector.hom (((koszulTensorBraidingIso K K).hom.f 2).hom input) = -1 :=
  braided_value

example : ((koszulTensorBraidingIso K K).hom.f 2).hom input ≠ input := by
  intro h
  have hv := congrArg detector.hom h
  rw [braided_value, input_value] at hv
  exact (by decide : (-1 : ℤ) ≠ 0) hv

private instance : TotalComplexShapeSymmetrySymmetry c c c where
  σ_symm i j := by
    change (j * i).negOnePow = (i * j).negOnePow
    exact congrArg Int.negOnePow (mul_comm j i)

example : (koszulTensorBraidingIso K K).hom ≫ (koszulTensorBraidingIso K K).hom =
    𝟙 (tensorObj K K) :=
  koszulTensorBraidingIso_hom_hom K K

private abbrev Kℕ : ChainComplex C ℕ :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℕ)).obj (fun _ => M)

example : (koszulTensorBraidingIso Kℕ Kℕ).hom ≫ (koszulTensorBraidingIso Kℕ Kℕ).hom =
    𝟙 (tensorObj Kℕ Kℕ) :=
  koszulTensorBraidingIso_hom_hom Kℕ Kℕ

private abbrev twice : K ⟶ K := 𝟙 K + 𝟙 K
private abbrev thrice : K ⟶ K := (3 : ℕ) • 𝟙 K

example : tensorHom twice thrice ≫ (koszulTensorBraidingIso K K).hom =
    (koszulTensorBraidingIso K K).hom ≫ tensorHom thrice twice :=
  koszulTensorBraidingIso_hom_naturality twice thrice

end KoszulTensorBraidingTests
