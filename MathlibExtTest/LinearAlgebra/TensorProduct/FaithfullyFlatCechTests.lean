/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatCech
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ULift

/-!
# Tensor descent for a split cover with nonflat coefficients

The diagonal algebra ℤ → ℤ × ℤ is free and faithfully flat. The coefficient module is
ULift²(ZMod 6), which is not flat over ℤ. The two cover idempotents give overlap coordinates
one and minus one, detected as one and five modulo six. Their sum lies in the image of the
Čech unit. The scalar-extended contraction has a genuinely nonzero negative value.

Multiplication by two on the coefficient module gives nonzero unit and overlap coordinates.
The original maps, signed difference and exactness are used on these explicitly formed points.
-/

set_option autoImplicit false
noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.FaithfullyFlatCech

private abbrev B := ℤ × ℤ
private abbrev M := ULift.{2} (ZMod 6)
private abbrev m : M := ULift.up (1 : ZMod 6)
private abbrev e₁ : B := (1, 0)
private abbrev e₂ : B := (0, 1)

private instance : Module.Free ℤ B := inferInstance
private instance : Module.FaithfullyFlat ℤ B := inferInstance

private abbrev η := TensorProduct.cechUnit ℤ B M
private abbrev δ := TensorProduct.cechDifference ℤ B M

private def first : B ⊗[ℤ] M →ₗ[ℤ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℤ M).comp (LinearMap.fst ℤ ℤ ℤ))

private def second : B ⊗[ℤ] M →ₗ[ℤ] M :=
  TensorProduct.lift ((LinearMap.lsmul ℤ M).comp (LinearMap.snd ℤ ℤ ℤ))

private def overlap : B ⊗[ℤ] (B ⊗[ℤ] M) →ₗ[ℤ] M :=
  TensorProduct.lift
    (((LinearMap.lsmul ℤ M).compl₂ second).comp (LinearMap.fst ℤ ℤ ℤ))

private lemma first_tmul (b : B) (x : M) : first (b ⊗ₜ[ℤ] x) = b.1 • x := rfl

private lemma second_tmul (b : B) (x : M) : second (b ⊗ₜ[ℤ] x) = b.2 • x := rfl

private lemma overlap_tmul (b c : B) (x : M) :
    overlap (b ⊗ₜ[ℤ] (c ⊗ₜ[ℤ] x)) = b.1 • (c.2 • x) := rfl

private lemma overlap_difference (b : B) (x : M) :
    overlap (δ (b ⊗ₜ[ℤ] x)) = (b.1 - b.2) • x := by
  rw [TensorProduct.cechDifference_tmul, map_sub]
  simp only [overlap_tmul]
  change b.1 • ((1 : ℤ) • x) - (1 : ℤ) • (b.2 • x) = (b.1 - b.2) • x
  simp only [one_smul, sub_smul]

private lemma overlap_point : overlap (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m)) = m := by
  simpa only [e₁, e₂, one_smul] using (overlap_tmul e₁ e₂ m)

private lemma m_ne_zero : m ≠ 0 := by
  intro h
  have hv := congrArg ULift.down h
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

private lemma overlap_first : (overlap (δ (e₁ ⊗ₜ[ℤ] m))).down = (1 : ZMod 6) := by
  simpa only [e₁, sub_zero, one_smul] using
    (congrArg ULift.down (overlap_difference e₁ m))

private lemma overlap_second : (overlap (δ (e₂ ⊗ₜ[ℤ] m))).down = (5 : ZMod 6) := by
  calc
    (overlap (δ (e₂ ⊗ₜ[ℤ] m))).down = (-m).down := by
      simpa only [e₂, zero_sub, neg_smul, one_smul] using
        (congrArg ULift.down (overlap_difference e₂ m))
    _ = 5 := by decide

private lemma disjoint_contraction :
    TensorProduct.cechScalarAction ℤ B M (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m)) = 0 := by
  rw [TensorProduct.cechScalarAction_tmul]
  have h : e₁ * e₂ = 0 := rfl
  rw [h, TensorProduct.zero_tmul]

private lemma negative_contraction :
    TensorProduct.cechScalarAction ℤ B (B ⊗[ℤ] M)
        (δ.lTensor B (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))) =
      -(e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m)) := by
  have h := LinearMap.congr_fun
    (TensorProduct.cechScalarAction_comp_lTensor_difference ℤ B M)
    (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))
  change TensorProduct.cechScalarAction ℤ B (B ⊗[ℤ] M)
      (δ.lTensor B (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))) =
    η.lTensor B (TensorProduct.cechScalarAction ℤ B M
      (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))) - (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m)) at h
  rw [disjoint_contraction, map_zero, zero_sub] at h
  exact h

private abbrev coefficientMap : M →ₗ[ℤ] M :=
  (2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)

example : Module.FaithfullyFlat ℤ B := inferInstance

example : ¬ Module.Flat ℤ M := by
  intro h
  letI : Module.Flat ℤ M := h
  have hr : IsRegular (6 : ℤ) := isRegular_iff_ne_zero.mpr (by decide)
  have hz : (6 : ℤ) • m = 0 := by
    apply ULift.ext
    change (6 : ℤ) • (1 : ZMod 6) = 0
    exact (Int.cast_smul_eq_zsmul (ZMod 6) (6 : ℤ) (1 : ZMod 6)).symm.trans
      (by decide : (6 : ZMod 6) • (1 : ZMod 6) = 0)
  have hm : m = 0 := Module.Flat.isSMulRegular_of_isRegular (M := M) hr
    (hz.trans (smul_zero (6 : ℤ)).symm)
  exact m_ne_zero hm

example : Function.Exact η δ := TensorProduct.cech_exact ℤ B M

example : Function.Exact (η.lTensor B) (δ.lTensor B) :=
  TensorProduct.cech_lTensor_exact ℤ B M

example : Function.Injective η := TensorProduct.cechUnit_injective ℤ B M

example : η m ≠ 0 := by
  intro h
  apply m_ne_zero
  exact (TensorProduct.cechUnit_injective ℤ B M) (h.trans (map_zero η).symm)

example : (first (η m)).down = (1 : ZMod 6) := by
  simpa only [η, TensorProduct.cechUnit, TensorProduct.mk_apply, one_smul] using
    (congrArg ULift.down (first_tmul (1 : B) m))

example : (second (η m)).down = (1 : ZMod 6) := by
  simpa only [η, TensorProduct.cechUnit, TensorProduct.mk_apply, one_smul] using
    (congrArg ULift.down (second_tmul (1 : B) m))

example : (overlap (δ (e₁ ⊗ₜ[ℤ] m))).down = (1 : ZMod 6) := overlap_first

example : (overlap (δ (e₂ ⊗ₜ[ℤ] m))).down = (5 : ZMod 6) := overlap_second

example : δ (e₁ ⊗ₜ[ℤ] m) ≠ 0 := by
  intro h
  have hv := congrArg (fun z => (overlap z).down) h
  rw [overlap_first, map_zero] at hv
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

example : δ ((e₁ ⊗ₜ[ℤ] m) + (e₂ ⊗ₜ[ℤ] m)) = 0 := by
  rw [← TensorProduct.add_tmul]
  have h : e₁ + e₂ = 1 := rfl
  rw [h, TensorProduct.cechDifference_tmul, sub_self]

example : TensorProduct.cechScalarAction ℤ B M (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m)) = 0 :=
  disjoint_contraction

example : TensorProduct.cechScalarAction ℤ B M (e₁ ⊗ₜ[ℤ] (e₁ ⊗ₜ[ℤ] m)) =
    e₁ ⊗ₜ[ℤ] m := by
  simpa only [e₁] using (TensorProduct.cechScalarAction_tmul ℤ B M e₁ e₁ m)

example : (overlap (TensorProduct.cechScalarAction ℤ B (B ⊗[ℤ] M)
    (δ.lTensor B (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))))).down = (5 : ZMod 6) := by
  calc
    (overlap (TensorProduct.cechScalarAction ℤ B (B ⊗[ℤ] M)
      (δ.lTensor B (e₁ ⊗ₜ[ℤ] (e₂ ⊗ₜ[ℤ] m))))).down = (-m).down := by
        rw [negative_contraction, map_neg, overlap_point]
    _ = 5 := by decide

example : TensorProduct.map (LinearMap.id : B →ₗ[ℤ] B) coefficientMap (η m) =
    η (coefficientMap m) := rfl

example : (first (η (coefficientMap m))).down = (2 : ZMod 6) := by
  calc
    (first (η (coefficientMap m))).down = (coefficientMap m).down := by
      simp only [η, TensorProduct.cechUnit, TensorProduct.mk_apply, first_tmul, one_smul]
    _ = 2 := by decide

example : (coefficientMap.lTensor B).lTensor B (δ (e₁ ⊗ₜ[ℤ] m)) =
    δ (coefficientMap.lTensor B (e₁ ⊗ₜ[ℤ] m)) := by
  simp only [TensorProduct.cechDifference_tmul, LinearMap.lTensor_tmul, map_sub]

end MathlibExtTest.FaithfullyFlatCech
