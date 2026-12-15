/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.LinearAlgebra.TensorProduct.ModuleMap
public import MathlibExt.LinearAlgebra.TensorProduct.ModuleMapSemilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Roundtrips for actual tensor-algebra module maps

Multiplication by 1+I gives a nonzero complex-linear map. Twisted conjugation
gives a real-linear map equivariant for conjugation of both algebra factors.
The tensor-linear and tensor-semilinear packages retain these actual values.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ModuleMapRoundtripSmoke

private def linear : ℂ →ₗ[ℂ] ℂ := (1 + Complex.I : ℂ) • LinearMap.id

private theorem linear_equivariant (a x : ℂ) :
    linear (a • x) = a • linear x :=
  linear.map_smul a x

private def fullLinear :=
  TensorProduct.Algebra.ofLinearMap (k := ℂ) (A := ℂ) (B := ℂ)
    linear linear_equivariant linear_equivariant

example :
    (TensorProduct.Algebra.toLeftLinearMap (k := ℂ) (A := ℂ) (B := ℂ)
        fullLinear).restrictScalars ℂ = linear ∧
      (TensorProduct.Algebra.toRightLinearMap (k := ℂ) (A := ℂ) (B := ℂ)
        fullLinear).restrictScalars ℂ = linear := by
  exact ⟨TensorProduct.Algebra.toLeftLinearMap_ofLinearMap linear
      linear_equivariant linear_equivariant,
    TensorProduct.Algebra.toRightLinearMap_ofLinearMap linear
      linear_equivariant linear_equivariant⟩

example :
    fullLinear (1 - Complex.I) = 2 ∧
      TensorProduct.Algebra.toLeftLinearMap (k := ℂ) (A := ℂ) (B := ℂ)
        fullLinear (1 - Complex.I) = 2 ∧
      TensorProduct.Algebra.toRightLinearMap (k := ℂ) (A := ℂ) (B := ℂ)
        fullLinear (1 - Complex.I) = 2 := by
  constructor
  · rw [fullLinear, TensorProduct.Algebra.ofLinearMap_apply]
    norm_num [linear, smul_apply, LinearMap.id_apply, smul_eq_mul,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  · constructor <;>
      simp only [TensorProduct.Algebra.toLeftLinearMap_apply,
        TensorProduct.Algebra.toRightLinearMap_apply, fullLinear,
        TensorProduct.Algebra.ofLinearMap_apply] <;>
      norm_num [linear, smul_apply, LinearMap.id_apply, smul_eq_mul,
        Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private def phi : ℂ →ₐ[ℝ] ℂ := Complex.conjAe.toAlgHom
private def twist : ℂ →ₗ[ℝ] ℂ := (1 + Complex.I : ℂ) • Complex.conjAe.toLinearMap

private theorem twist_equivariant (a x : ℂ) :
    twist (a • x) = phi a • twist x := by
  change (1 + Complex.I) * phi (a * x) =
    phi a * ((1 + Complex.I) * phi x)
  rw [map_mul]
  ring

private def fullTwist :=
  TensorProduct.Algebra.ofSemilinearMap phi phi twist
    twist_equivariant twist_equivariant

example :
    TensorProduct.Algebra.toGroundLinearMap phi phi fullTwist = twist ∧
      ((TensorProduct.Algebra.semilinearMapEquiv phi phi) fullTwist).val = twist := by
  constructor
  · exact TensorProduct.Algebra.toGroundLinearMap_ofSemilinearMap phi phi
      twist twist_equivariant twist_equivariant
  · change TensorProduct.Algebra.toGroundLinearMap phi phi fullTwist = twist
    exact TensorProduct.Algebra.toGroundLinearMap_ofSemilinearMap phi phi
      twist twist_equivariant twist_equivariant

example :
    ((TensorProduct.Algebra.semilinearMapEquiv phi phi).symm
      ⟨twist, twist_equivariant, twist_equivariant⟩) (1 - Complex.I) =
        2 * Complex.I := by
  change TensorProduct.Algebra.ofSemilinearMap phi phi twist
    twist_equivariant twist_equivariant (1 - Complex.I) = _
  rw [TensorProduct.Algebra.ofSemilinearMap_apply]
  norm_num [twist, smul_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private abbrev Coeff := ℂ ⊗[ℝ] ℂ
private abbrev sigma := (Algebra.TensorProduct.map phi phi).toRingHom
private abbrev rho :=
  (Algebra.TensorProduct.map (phi.comp phi) (phi.comp phi)).toRingHom

private theorem compositionTriple : RingHomCompTriple sigma sigma rho :=
  ⟨(congrArg (fun h : Coeff →ₐ[ℝ] Coeff => h.toRingHom)
    (Algebra.TensorProduct.map_comp phi phi phi phi)).symm⟩

example :
    letI : Module Coeff ℂ := TensorProduct.Algebra.module
    letI : RingHomCompTriple sigma sigma rho := compositionTriple
    (fullTwist.comp fullTwist) (1 + Complex.I) = 2 + 2 * Complex.I := by
  let : Module Coeff ℂ := TensorProduct.Algebra.module
  let : RingHomCompTriple sigma sigma rho := compositionTriple
  have h := TensorProduct.Algebra.ofSemilinearMap_comp_semilinear phi phi phi phi twist twist
    twist_equivariant twist_equivariant twist_equivariant twist_equivariant
  have hv := congrArg (fun F : ℂ →ₛₗ[rho] ℂ => F (1 + Complex.I)) h
  calc
    (fullTwist.comp fullTwist) (1 + Complex.I) =
        (twist.comp twist) (1 + Complex.I) := by
      simpa only [fullTwist, TensorProduct.Algebra.ofSemilinearMap_apply] using hv
    _ = 2 + 2 * Complex.I := by
      norm_num [twist, LinearMap.comp_apply, smul_apply,
        Complex.ext_iff, Complex.mul_re, Complex.mul_im]

end ModuleMapRoundtripSmoke
