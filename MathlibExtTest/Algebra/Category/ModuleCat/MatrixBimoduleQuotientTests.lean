/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Category.ModuleCat.Bimodule
import MathlibExt.Algebra.Module.QuotientScalars
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Noncommuting matrix endpoint actions and quotient-linear maps

The matrix ring acts on itself on the left and right. Its combined enveloping-ring action
sends a pure tensor to `a*x*b`, with a nonzero matrix-unit value. Reconstruction preserves
these coefficient maps. Reduction of integer entries modulo six gives a nontrivial
annihilating kernel ideal; right multiplication descends linearly for Mathlib's canonical
quotient scalar action and preserves a nonzero matrix unit.
-/

noncomputable section
open CategoryTheory MulOpposite
open scoped TensorProduct

namespace MathlibExtTest.MatrixBimoduleQuotient
private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev E := R ⊗[ℤ] Rᵐᵒᵖ
private instance : SMulCommClass R Rᵐᵒᵖ R where
  smul_comm a b x := by
    change a * (x * b.unop) = (a * x) * b.unop
    exact (mul_assoc a x b.unop).symm
private instance : Module E R := ModuleCat.Bimodule.combinedModule R R
private abbrev X : ModuleCat.{0} E := ModuleCat.of E R
private def e00 : R := Matrix.single 0 0 1
private def e01 : R := Matrix.single 0 1 1
private def e10 : R := Matrix.single 1 0 1
private def e11 : R := Matrix.single 1 1 1

example (a x b : R) : X.isModule.smul (a ⊗ₜ[ℤ] op b) x = a * x * b := by
  change a * (x * b) = (a * x) * b
  exact (mul_assoc a x b).symm

example : X.isModule.smul (e01 ⊗ₜ[ℤ] op e10) e11 = e00 := by
  change e01 * (e11 * e10) = e00
  simp [e00, e01, e10, e11]

example : ModuleCat.Bimodule.leftModule R X = (inferInstance : Module R R) :=
  ModuleCat.Bimodule.leftModule_ofTensor R R

example : ModuleCat.Bimodule.rightModule R X = (inferInstance : Module Rᵐᵒᵖ R) :=
  ModuleCat.Bimodule.rightModule_ofTensor R R

example : (ModuleCat.Bimodule.reconstructedIso R X).hom.hom e00 = e00 :=
  ModuleCat.Bimodule.reconstructedIso_hom_apply R X e00

example : (ModuleCat.Bimodule.reconstructedMap R ((2 : ℤ) • (𝟙 X))).hom e00 = 2 • e00 := by
  rw [ModuleCat.Bimodule.reconstructedMap_apply]
  rfl

example : e01 * e10 ≠ e10 * e01 := by
  intro h
  have hx := congrArg (fun x : R => x 0 0) h
  simp [e01, e10] at hx

private abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 6)
private def reduction : R →+* S := (Int.castRingHom (ZMod 6)).mapMatrix
private instance : Module R S := Module.compHom S reduction
private abbrev I := RingHom.ker reduction
private lemma annihilated : Module.IsTorsionBySet R S I := by
  intro x a
  have ha : reduction (a : R) = 0 := RingHom.mem_ker.mp a.property
  change reduction (a : R) * x = 0
  rw [ha, zero_mul]
private def s01 : S := Matrix.single 0 1 1
private def s10 : S := Matrix.single 1 0 1
private def s11 : S := Matrix.single 1 1 1
private def rightProjection : S →ₗ[R] S where
  toFun x := x * s11
  map_add' x y := add_mul x y s11
  map_smul' a x := by
    change (reduction a * x) * s11 = reduction a * (x * s11)
    exact mul_assoc _ _ _
private abbrev quotientMap :=
  Module.IsTorsionBySet.mapLinear annihilated annihilated rightProjection

example : quotientMap s01 = s01 := by
  rw [Module.IsTorsionBySet.mapLinear_apply]
  change s01 * s11 = s01
  simp [s01, s11]

example : quotientMap s10 = 0 := by
  rw [Module.IsTorsionBySet.mapLinear_apply]
  change s10 * s11 = 0
  simp [s10, s11, Matrix.single_mul_single_of_ne]

example : quotientMap s01 ≠ 0 := by
  rw [Module.IsTorsionBySet.mapLinear_apply]
  intro h
  have hx := congrArg (fun x : S => x 0 1) h
  change (s01 * s11) 0 1 = 0 at hx
  have hv : (s01 * s11) 0 1 = (1 : ZMod 6) := by simp [s01, s11]
  exact (by decide : (1 : ZMod 6) ≠ 0) (hv.symm.trans hx)

example (a : R) (x : S) :
    letI := annihilated.module
    quotientMap (Ideal.Quotient.mk I a • x) = Ideal.Quotient.mk I a • quotientMap x := by
  letI := annihilated.module
  exact quotientMap.map_smul (Ideal.Quotient.mk I a) x

end MathlibExtTest.MatrixBimoduleQuotient
