/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.Matrix.NormalizedFrame
import MathlibExt.Algebra.Homology.Hochschild.Matrix.ConnesTraceWorkingHeight
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Homology.Homotopy
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# A normalized matrix frame on nonfree projective coefficients

Let R = (ℤ/6) × (ℤ/6) act on A = Mat₂(ℤ/6) through its first factor. Entrywise inclusion
in Mat₂(R) has a linear retraction, so A is projective over R. The second idempotent
annihilates A, which obstructs freeness.

The two frame pairs (E01,E10) and (E10,E01) satisfy Σ μᵢλᵢ = 1. Their normalized-frame
chain map sends the degree-zero E01 word to zero and exchanges the diagonal matrix units.
It is therefore distinct from the identity. The actual constructed chain homotopy has
boundary −E01 on that word, detected by its (0,1)-entry. The frame indices live in Type 1
and the coefficient complex in Type 2; no field, flatness or comparison certificate is used.
-/

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace MathlibExtTest.Hochschild.NormalizedFrameWorkingHeight

private abbrev F := ZMod 6
private abbrev R := F × F
private abbrev A := Matrix (Fin 2) (Fin 2) F
private abbrev B := Matrix (Fin 2) (Fin 2) R
private abbrev J := ULift.{1} (Fin 2)

private instance : Fact (1 < 6) := ⟨by norm_num⟩
private instance firstFactorAlgebra : Algebra R F := (RingHom.fst F F).toAlgebra

private def splitInclusion : A →ₗ[R] B where
  toFun x i j := (x i j, 0)
  map_add' x y := by ext i j <;> rfl
  map_smul' r x := by
    apply Matrix.ext
    intro i j
    apply Prod.ext
    · rfl
    · change (0 : F) = r.2 * 0
      exact (mul_zero r.2).symm

private def splitRetraction : B →ₗ[R] A where
  toFun x i j := (x i j).1
  map_add' x y := by ext i j <;> rfl
  map_smul' r x := by ext i j <;> rfl

private instance : Module.Projective R A :=
  Module.Projective.of_split splitInclusion splitRetraction (by ext x i j <;> rfl)

private theorem nonfree : ¬ Module.Free R A := by
  intro h
  let _ := h
  let _ : FaithfulSMul R A := inferInstance
  have he : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (fun x : A => by
    ext i j
    change (0 : F) * x i j = (0 : F) * x i j
    rfl)
  have hs := congrArg Prod.snd he
  norm_num at hs

private def e01 : A := !![0, 1; 0, 0]
private def e10 : A := !![0, 0; 1, 0]
private def e00 : A := !![1, 0; 0, 0]
private def e11 : A := !![0, 0; 0, 1]

private def μ (j : J) : A := if j.down = 0 then e01 else e10
private def «λ» (j : J) : A := if j.down = 0 then e10 else e01

private theorem normalization : (∑ j : J, μ j * «λ» j) = 1 := by
  rw [Fintype.sum_equiv (Equiv.ulift : J ≃ Fin 2) _
    (fun i => μ (ULift.up i) * «λ» (ULift.up i)) (by intro j; cases j; rfl)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [μ, «λ», e01, e10, Matrix.mul_apply, Fin.sum_univ_two]

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

private abbrev C : ChainComplex (ModuleCat.{2} R) ℕ :=
  ModuleCat.Algebra.Hochschild.chainComplex R A (ULift.{2} A)

private def frameMap : C ⟶ C :=
  ModuleCat.Algebra.Hochschild.Matrix.normalizedFrameChainMapAt.{2}
    R A A J μ «λ» normalization

private def frameHomotopy : Homotopy frameMap (𝟙 C) :=
  ModuleCat.Algebra.Hochschild.Matrix.normalizedFrameChainHomotopyAt.{2}
    R A A J μ «λ» normalization

private def baseZeroEval : A ⊗[R] TensorPower R 0 A →ₗ[R] A :=
  ((TensorProduct.congr (LinearEquiv.refl R A)
    (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => A) (Fin 0))).trans
      (TensorProduct.rid R A)).toLinearMap

private def zeroEval : C.X 0 →ₗ[R] A :=
  baseZeroEval.comp
    (show ULift.{2} A ⊗[R] TensorPower R 0 A ≃ₗ[R] A ⊗[R] TensorPower R 0 A from
      ModuleCat.Algebra.Hochschild.coefficientUnliftEquiv R A A 0).toLinearMap

private def point (x : A) : C.X 0 :=
  ULift.up x ⊗ₜ[R] PiTensorProduct.tprod R (fun i : Fin 0 => Fin.elim0 i)

private theorem baseZeroEval_pure (x : A) :
    baseZeroEval (x ⊗ₜ[R] PiTensorProduct.tprod R (fun i : Fin 0 => Fin.elim0 i)) = x := by
  simp [baseZeroEval, PiTensorProduct.isEmptyEquiv_apply_tprod]

private theorem zeroEval_point (x : A) : zeroEval (point x) = x := by
  let e : ULift.{2} A ⊗[R] TensorPower R 0 A ≃ₗ[R] A ⊗[R] TensorPower R 0 A :=
    ModuleCat.Algebra.Hochschild.coefficientUnliftEquiv R A A 0
  have h : e (point x) =
      x ⊗ₜ[R] PiTensorProduct.tprod R (fun i : Fin 0 => Fin.elim0 i) :=
    ModuleCat.Algebra.Hochschild.coefficientUnliftEquiv_tprod
      R A A 0 (ULift.up x) (fun i : Fin 0 => Fin.elim0 i)
  change baseZeroEval (e (point x)) = x
  exact (congrArg baseZeroEval h).trans (baseZeroEval_pure x)

private theorem sum_finOne_function {D : Type*} [AddCommMonoid D]
    (f : J → J → D) :
    (∑ γ : Fin 1 → J, f (γ 0) (γ 1)) = ∑ j : J, f j j := by
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) J) _ _ (fun γ =>
    congrArg₂ f
      (congrArg γ (show (0 : Fin 1) = default from Subsingleton.elim _ _))
      (congrArg γ (show (1 : Fin 1) = default from Subsingleton.elim _ _)))

private theorem baseZeroEval_tprod (x : A) (a : Fin 0 → A) :
    baseZeroEval (x ⊗ₜ[R] PiTensorProduct.tprod R a) = x := by
  have ha : a = (fun i : Fin 0 => Fin.elim0 i) := by
    funext i
    exact Fin.elim0 i
  rw [ha]
  exact baseZeroEval_pure x

private theorem regular_bimodule_action {T : Type*} [Monoid T] (a x b : T) :
    a • (op b • x) = a * (x * b) := rfl

private theorem frame_zero_eval (x : A) :
    zeroEval ((frameMap.f 0).hom (point x)) = e10 * (x * e01) + e01 * (x * e10) := by
  have hp := ModuleCat.Algebra.Hochschild.Matrix.normalizedFrameChainMapAt_down_tprod.{2}
    R A A J μ «λ» normalization 0 x (fun i : Fin 0 => Fin.elim0 i)
  have he := congrArg (fun z => baseZeroEval z) hp
  change zeroEval ((frameMap.f 0).hom (point x)) = _ at he
  simp only [map_sum, baseZeroEval_tprod, regular_bimodule_action] at he
  calc
    _ = ∑ γ : Fin 1 → J, «λ» (γ 0) * (x * μ (γ 1)) := he
    _ = ∑ j : J, «λ» j * (x * μ j) :=
      sum_finOne_function (fun i j => «λ» i * (x * μ j))
    _ = ∑ i : Fin 2, «λ» (ULift.up i) * (x * μ (ULift.up i)) :=
      Fintype.sum_equiv (Equiv.ulift : J ≃ Fin 2) _ _ (by intro j; cases j; rfl)
    _ = _ := by simp [«λ», μ, Fin.sum_univ_two]

private theorem frame_kills_e01 : zeroEval ((frameMap.f 0).hom (point e01)) = 0 := by
  rw [frame_zero_eval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e01, e10, Matrix.mul_apply, Fin.sum_univ_two]

private theorem homotopy_boundary :
    zeroEval ((C.d 1 0).hom ((frameHomotopy.hom 0 1).hom (point e01))) = -e01 := by
  have hz : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
    change ((ComplexShape.down ℕ).next 0) + 1 ≠ 0
    exact Nat.succ_ne_zero _
  have he := frameHomotopy.comm 0
  rw [dNext_eq_zero (C := C) (D := C) frameHomotopy.hom 0 hz,
    prevD_eq (C := C) (D := C) frameHomotopy.hom
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
    zero_add] at he
  have hv := congrArg (fun f : C.X 0 ⟶ C.X 0 => zeroEval (f.hom (point e01))) he
  change zeroEval ((frameMap.f 0).hom (point e01)) =
    zeroEval ((C.d 1 0).hom ((frameHomotopy.hom 0 1).hom (point e01))) +
      zeroEval (point e01) at hv
  rw [frame_kills_e01, zeroEval_point] at hv
  simpa [add_assoc] using congrArg (fun x : A => x + (-e01)) hv.symm

example : Module.Projective R A := inferInstance

example : ¬ Module.Free R A := nonfree

example : (∑ j : J, μ j * «λ» j) = 1 := normalization

example : zeroEval (point e01) 0 1 = 1 := by rw [zeroEval_point]; norm_num [e01]

example : point e01 ≠ 0 := by
  intro h
  have he := congrArg (fun z : C.X 0 => zeroEval z 0 1) h
  rw [zeroEval_point, map_zero] at he
  norm_num [e01] at he

example : zeroEval ((frameMap.f 0).hom (point e01)) = 0 := frame_kills_e01

example : zeroEval ((frameMap.f 0).hom (point e00)) = e11 := by
  rw [frame_zero_eval]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e00, e01, e10, e11, Matrix.mul_apply, Fin.sum_univ_two]

example : frameMap ≠ 𝟙 C := by
  intro h
  have he := congrArg (fun f : C ⟶ C => zeroEval ((f.f 0).hom (point e01))) h
  rw [frame_kills_e01] at he
  change (0 : A) = zeroEval (point e01) at he
  rw [zeroEval_point] at he
  have hv := congrArg (fun x : A => x 0 1) he
  norm_num [e01] at hv

example :
    zeroEval ((C.d 1 0).hom ((frameHomotopy.hom 0 1).hom (point e01))) = -e01 :=
  homotopy_boundary

example : (C.d 1 0).hom ((frameHomotopy.hom 0 1).hom (point e01)) ≠ 0 := by
  intro h
  have he := congrArg (fun z : C.X 0 => zeroEval z 0 1) h
  rw [homotopy_boundary, map_zero] at he
  norm_num [e01] at he

end MathlibExtTest.Hochschild.NormalizedFrameWorkingHeight
