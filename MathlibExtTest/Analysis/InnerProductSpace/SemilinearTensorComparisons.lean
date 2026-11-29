/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.LinearPMap.NaturalComposition
public import MathlibExt.LinearAlgebra.TensorProduct.ModuleMapSemilinear
public import MathlibExt.LinearAlgebra.TensorProduct.HomFiniteFactor
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.NormNum

/-!
# Partial maps and tensor comparisons on complex Hilbert vectors

The factors use their usual real and complex scalar actions and inner products.
A rotation followed by restriction to the real axis has a proper natural domain.
Conjugation acts on both algebra-tensor coefficients. The Hom and product tensor
comparisons retain actual nonreal values, including an infinite product index.
-/

@[expose] public section

open scoped TensorProduct ComplexConjugate InnerProductSpace

namespace MathlibExtTest.SemilinearTensorComparisons

noncomputable section

private def rotate : ℂ →ₗ[ℝ] ℂ where
  toFun z := Complex.I * z
  map_add' x y := mul_add Complex.I x y
  map_smul' c z := by
    change Complex.I * (c • z) = c • (Complex.I * z)
    simp only [Algebra.smul_def]
    ring

private def realAxis : Submodule ℝ ℂ := LinearMap.ker Complex.imLm

private def axisMap : SemilinearPMap (RingHom.id ℝ) ℂ ℂ :=
  ⟨realAxis, realAxis.subtype⟩

private def fullRotation : SemilinearPMap (RingHom.id ℝ) ℂ ℂ :=
  ⟨⊤, rotate.comp (⊤ : Submodule ℝ ℂ).subtype⟩

private theorem imagInRotationDomain :
    Complex.I ∈ (axisMap.naturalComp fullRotation).domain := by
  rw [SemilinearPMap.mem_domain_naturalComp]
  refine ⟨by simp [fullRotation], ?_⟩
  change (Complex.I * Complex.I).im = 0
  norm_num

example :
    (1 : ℂ) ∉ (axisMap.toLinearPMap.naturalComp fullRotation.toLinearPMap).domain := by
  rw [LinearPMap.mem_domain_naturalComp]
  rintro ⟨hx, hvalue⟩
  change (Complex.I * (1 : ℂ)).im = 0 at hvalue
  norm_num at hvalue

private theorem partialRotationValue :
    axisMap.naturalComp fullRotation ⟨Complex.I, imagInRotationDomain⟩ = -1 := by
  have hx : Complex.I ∈ fullRotation.domain := by simp [fullRotation]
  have hvalue : fullRotation ⟨Complex.I, hx⟩ ∈ axisMap.domain := by
    change (Complex.I * Complex.I).im = 0
    norm_num
  rw [SemilinearPMap.naturalComp_apply axisMap fullRotation Complex.I
    imagInRotationDomain hx hvalue]
  change Complex.I * Complex.I = -1
  exact Complex.I_mul_I

example :
    ⟪axisMap.naturalComp fullRotation ⟨Complex.I, imagInRotationDomain⟩,
      axisMap.naturalComp fullRotation ⟨Complex.I, imagInRotationDomain⟩⟫_ℝ = 1 := by
  rw [partialRotationValue, Complex.inner]
  norm_num

section AlgebraTensor

local instance instTensorAlgebraModule : Module (ℂ ⊗[ℝ] ℂ) ℂ := TensorProduct.Algebra.module

private theorem conjCoefficient (a x : ℂ) :
    Complex.conjAe.toLinearMap (a • x) =
      Complex.conjAe.toAlgHom a • Complex.conjAe.toLinearMap x := by
  change conj (a * x) = conj a * conj x
  exact map_mul _ _ _

private def tensorConjugation :=
  TensorProduct.Algebra.ofSemilinearMap Complex.conjAe.toAlgHom
    Complex.conjAe.toAlgHom Complex.conjAe.toLinearMap conjCoefficient conjCoefficient

example :
    tensorConjugation (((Complex.I ⊗ₜ[ℝ] (1 + Complex.I) : ℂ ⊗[ℝ] ℂ)) •
      (2 + Complex.I)) = -3 - Complex.I := by
  simp only [tensorConjugation, TensorProduct.Algebra.ofSemilinearMap_apply,
    TensorProduct.Algebra.smul_def,
    smul_eq_mul]
  change conj (Complex.I * ((1 + Complex.I) * (2 + Complex.I))) = -3 - Complex.I
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

end AlgebraTensor

private def imagScale : ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight Complex.I

example :
    TensorProduct.lid ℂ ℂ
      ((TensorProduct.homTensorFiniteFactorEquiv ℂ ℂ ℂ ℂ)
        (imagScale ⊗ₜ[ℂ] Complex.I) (1 + Complex.I)) = -1 - Complex.I := by
  change TensorProduct.lid ℂ ℂ
    ((TensorProduct.homTensorFiniteFactorEquiv ℂ ℂ ℂ ℂ).toLinearMap
      (imagScale ⊗ₜ[ℂ] Complex.I) (1 + Complex.I)) = -1 - Complex.I
  rw [TensorProduct.homTensorFiniteFactorEquiv_toLinearMap,
    TensorProduct.rTensorHomToHomRTensor_apply, TensorProduct.lid_tmul]
  change ((1 + Complex.I) * Complex.I) * Complex.I = -1 - Complex.I
  calc
    ((1 + Complex.I) * Complex.I) * Complex.I =
        (1 + Complex.I) * (Complex.I * Complex.I) := by ring
    _ = -1 - Complex.I := by rw [Complex.I_mul_I]; ring

private def infiniteCoefficients (n : ℕ) : ℂ := (n : ℂ) + 1 + Complex.I

example (n : ℕ) :
    TensorProduct.lid ℂ ℂ
      ((TensorProduct.piRightFiniteFactor ℂ (fun _ : ℕ => ℂ) ℂ)
        (Complex.I ⊗ₜ[ℂ] infiniteCoefficients) n) =
      -1 + ((n : ℂ) + 1) * Complex.I := by
  change TensorProduct.lid ℂ ℂ
    ((TensorProduct.piRightFiniteFactor ℂ (fun _ : ℕ => ℂ) ℂ).toLinearMap
      (Complex.I ⊗ₜ[ℂ] infiniteCoefficients) n) = _
  rw [TensorProduct.piRightFiniteFactor_toLinearMap, TensorProduct.piRightHom_tmul,
    TensorProduct.lid_tmul]
  change Complex.I * ((n : ℂ) + 1 + Complex.I) = -1 + ((n : ℂ) + 1) * Complex.I
  calc
    Complex.I * ((n : ℂ) + 1 + Complex.I) =
        ((n : ℂ) + 1) * Complex.I + Complex.I * Complex.I := by ring
    _ = -1 + ((n : ℂ) + 1) * Complex.I := by rw [Complex.I_mul_I]; ring

end

end MathlibExtTest.SemilinearTensorComparisons
