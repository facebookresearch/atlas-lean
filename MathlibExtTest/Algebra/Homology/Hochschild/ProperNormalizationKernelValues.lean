/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricEulerianProperNormalization
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# A nonzero unit class in the proper normalization kernel

Over A = ℚ[X] with its regular coefficient module, the proper degree-one class of 1⊗1 is
nonzero because both-positive relations vanish in that degree. Normalization kills its unit
tail. The native degreewise kernel comparison lifts this class to the actual categorical
kernel, where the exported contraction equation returns that nonzero element.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Symmetric

namespace MathlibExtTest.ProperNormalizationKernelValues

private abbrev A := Polynomial ℚ
private abbrev Q := algebraPositiveQuotientComplex ℚ A A
private abbrev Qn := algebraNormalizedPositiveQuotientComplex ℚ A A
private abbrev N : Q ⟶ Qn := algebraPositiveNormalization ℚ A A
private abbrev K := kernel N
private abbrev κ : K ⟶ Q := kernel.ι N

private abbrev unitWord : A ⊗[ℚ] TensorPower ℚ 1 A :=
  (1 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))
private abbrev properUnit : Q.X 1 := (algebraPositiveRelations ℚ A A 1).mkQ unitWord

private def evaluate : A ⊗[ℚ] TensorPower ℚ 1 A →ₗ[ℚ] A :=
  (LinearMap.mul' ℚ A).comp
    (TensorProduct.map (LinearMap.id : A →ₗ[ℚ] A)
      (PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0).toLinearMap)

private lemma evaluate_unit : evaluate unitWord = (1 : A) := by
  simp only [evaluate, unitWord, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.subsingletonEquiv_apply_tprod, LinearMap.mul'_apply, mul_one]

private lemma proper_unit_nonzero : properUnit ≠ 0 := by
  intro h
  have hm : unitWord ∈ algebraPositiveRelations ℚ A A 1 :=
    Submodule.Quotient.eq_zero_iff_mem.mp h
  rw [algebraPositiveRelations_low ℚ A A 1 (by decide)] at hm
  have hz : unitWord = 0 := by simpa only [Submodule.mem_bot] using hm
  have bad : (1 : A) = 0 := by
    simpa only [evaluate_unit, map_zero] using congrArg evaluate hz
  exact one_ne_zero bad

private lemma normalizes_to_zero : (N.f 1).hom properUnit = 0 := by
  have hq : (unitSubmodule ℚ A).mkQ (1 : A) = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr (one_mem_unitSubmodule ℚ A)
  have hn : algebraNormalizationLevelMap ℚ A A 1 unitWord = 0 := by
    change TensorProduct.AlgebraTensorModule.lTensor A A
      (PiTensorProduct.map (fun _ : Fin 1 => (unitSubmodule ℚ A).mkQ))
        ((1 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))) = 0
    rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, PiTensorProduct.map_tprod]
    simp only [hq]
    change (1 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (0 : Fin 1 → ModuleCat.Algebra.Hochschild.quotientCarrier ℚ A) = 0
    rw [(PiTensorProduct.tprod ℚ).map_zero, TensorProduct.tmul_zero]
  change (N.f 1).hom ((algebraPositiveRelations ℚ A A 1).mkQ unitWord) = 0
  rw [algebraPositiveNormalization_f_mkQ, hn, map_zero]

private def degreeIso (n : ℕ) :
    K.X n ≅ ModuleCat.of A (LinearMap.ker (N.f n).hom) :=
  asIso (kernelComparison N
      (HomologicalComplex.eval (ModuleCat A) (ComplexShape.down ℕ) n)) ≪≫
    ModuleCat.kernelIsoKer (N.f n)

private lemma degreeIso_inv_projection (n : ℕ) :
    (degreeIso n).inv ≫ κ.f n = ModuleCat.ofHom (LinearMap.ker (N.f n).hom).subtype := by
  let e : K.X n ≅ kernel (N.f n) :=
    asIso (kernelComparison N
      (HomologicalComplex.eval (ModuleCat A) (ComplexShape.down ℕ) n))
  have hc : e.hom ≫ kernel.ι (N.f n) = κ.f n :=
    kernelComparison_comp_ι N
      (HomologicalComplex.eval (ModuleCat A) (ComplexShape.down ℕ) n)
  have hd : e.inv ≫ κ.f n = kernel.ι (N.f n) := by
    rw [← hc, Iso.inv_hom_id_assoc]
  calc
    _ = (ModuleCat.kernelIsoKer (N.f n)).inv ≫ (e.inv ≫ κ.f n) := Category.assoc _ _ _
    _ = (ModuleCat.kernelIsoKer (N.f n)).inv ≫ kernel.ι (N.f n) :=
      congrArg (fun t => (ModuleCat.kernelIsoKer (N.f n)).inv ≫ t) hd
    _ = ModuleCat.ofHom (LinearMap.ker (N.f n).hom).subtype :=
      ModuleCat.kernelIsoKer_inv_kernel_ι (N.f n)

private def kernelUnit : K.X 1 :=
  (degreeIso 1).inv.hom (⟨properUnit, normalizes_to_zero⟩ : LinearMap.ker (N.f 1).hom)

private lemma kernel_unit_projection : (κ.f 1).hom kernelUnit = properUnit := by
  have h := congrArg
    (fun t : ModuleCat.of A (LinearMap.ker (N.f 1).hom) ⟶ Q.X 1 =>
      t.hom (⟨properUnit, normalizes_to_zero⟩ : LinearMap.ker (N.f 1).hom))
    (degreeIso_inv_projection 1)
  simpa only [kernelUnit, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom] using h

private lemma kernel_unit_nonzero : kernelUnit ≠ 0 := by
  intro h
  have bad := congrArg (κ.f 1).hom h
  exact proper_unit_nonzero
    (kernel_unit_projection.symm.trans (bad.trans (κ.f 1).hom.map_zero))

private abbrev H : Homotopy (𝟙 K) 0 := algebraPositiveNormalizationKernelContraction ℚ A A

private lemma contraction_value :
    (H.hom 0 1).hom ((K.d 1 0).hom kernelUnit) +
      (K.d 2 1).hom ((H.hom 1 2).hom kernelUnit) = kernelUnit := by
  have h := H.comm 1
  rw [HomologicalComplex.dNext_eq H.hom
      (show (ComplexShape.down ℕ).Rel 1 0 from by decide),
    HomologicalComplex.prevD_eq H.hom
      (show (ComplexShape.down ℕ).Rel 2 1 from by decide)] at h
  have hv := congrArg (fun t : K.X 1 ⟶ K.X 1 => t.hom kernelUnit) h
  change kernelUnit = (H.hom 0 1).hom ((K.d 1 0).hom kernelUnit) +
    (K.d 2 1).hom ((H.hom 1 2).hom kernelUnit) + 0 at hv
  simpa only [add_zero] using hv.symm

example : properUnit ≠ 0 ∧ (N.f 1).hom properUnit = 0 :=
  ⟨proper_unit_nonzero, normalizes_to_zero⟩

example : ((algebraPositiveNormalizationHomotopyEquiv ℚ A A).hom.f 1).hom properUnit = 0 := by
  rw [algebraPositiveNormalizationHomotopyEquiv_hom]
  exact normalizes_to_zero

example : (κ.f 1).hom kernelUnit = properUnit ∧ kernelUnit ≠ 0 :=
  ⟨kernel_unit_projection, kernel_unit_nonzero⟩

example : (H.hom 0 1).hom ((K.d 1 0).hom kernelUnit) +
    (K.d 2 1).hom ((H.hom 1 2).hom kernelUnit) = kernelUnit := contraction_value

example : (H.hom 0 1).hom ((K.d 1 0).hom kernelUnit) +
    (K.d 2 1).hom ((H.hom 1 2).hom kernelUnit) ≠ 0 := by
  rw [contraction_value]
  exact kernel_unit_nonzero

example : ¬ Function.Injective (N.f 1).hom := by
  intro h
  exact proper_unit_nonzero (h (normalizes_to_zero.trans (N.f 1).hom.map_zero.symm))

end MathlibExtTest.ProperNormalizationKernelValues
