/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration
import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration.RelativeProjection
import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration.BaseMultiplication
import MathlibExt.LinearAlgebra.ExteriorPower.Projective
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-!
# Native stage quotients and a nonzero degree-zero class

The explicit quotient parameter is used from a downstream module after
opening the ProductFiltration scope. The same test covers the transported
quotient. An integral lifted factor and an ordinary integral factor give a
degree-zero class detected as one. The first excess stage and the
degree-zero kernel of exterior projection vanish. Independently formed
left and right degree-one words test the inclusive first-weight projection
and ordered left multiplication. A swapped module decomposition transports
a raw mixed tensor to a class with a nonzero scalar readout. Projectivity
is also checked for arbitrary coefficient and module universes with only
projectivity of the input module.
-/

universe uR uP

section ProjectiveOnly

/-- The imported guarantee uses only projectivity of the arbitrary module, before any
filtration scope is opened. No freeness or finiteness premise is supplied. -/
example (R : Type uR) [CommRing R] (P : Type uP) [AddCommGroup P] [Module R P]
    [Module.Projective R P] (n : ℕ) : Module.Projective R (⋀[R]^n P) := inferInstance

end ProjectiveOnly

noncomputable section
open scoped TensorProduct exteriorPower.ProductFiltration
open exteriorPower.ProductFiltration
universe u v w
namespace ProductFiltrationTests
example (R : Type u) [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (N : Type w) [AddCommGroup N] [Module R N]
    (m q : ℕ) (hq : q ≤ m) (z : filtration R M N m q) :
    associatedGradedEquiv R M N m q hq
      (Submodule.Quotient.mk (p := nextStage R M N m q) z) =
        coordinate R M N m (index m q hq) z.val :=
  associatedGradedEquiv_mk R M N m q hq z

example (R : Type u) [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (N : Type w) [AddCommGroup N] [Module R N]
    (m q : ℕ) (hq : q ≤ m)
    (z : transportedFiltration R M N (LinearEquiv.refl R (M × N)) m q) :
    transportedAssociatedGradedEquiv R M N (LinearEquiv.refl R (M × N)) m q hq
      (Submodule.Quotient.mk
        (p := transportedNextStage R M N (LinearEquiv.refl R (M × N)) m q) z) =
      transportedGradeProjection R M N (LinearEquiv.refl R (M × N)) m q hq z :=
  transportedAssociatedGradedEquiv_mk R M N (LinearEquiv.refl R (M × N)) m q hq z

example : Module.Projective (ZMod 6) (⋀[ZMod 6]^2 (Fin 2 → ZMod 6)) := inferInstance

private abbrev U := ULift.{1} ℤ
example : filtration ℤ U ℤ 0 0 = ⊤ ∧ filtration ℤ U ℤ 1 2 = ⊥ :=
  ⟨filtration_zero ℤ U ℤ 0, filtration_eq_bot ℤ U ℤ 1 2 (by decide)⟩

example : (exteriorPower.map 0 (LinearMap.snd ℤ U ℤ)).ker = ⊥ := by
  rw [ker_map_snd, filtration_eq_bot ℤ U ℤ 0 1 (by decide)]

private abbrev y :=
  exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → U) ⊗ₜ[ℤ]
    exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → ℤ)
private abbrev z : filtration ℤ U ℤ 0 0 := gradeSection ℤ U ℤ 0 0 (by decide) y
private abbrev c : associatedGraded ℤ U ℤ 0 0 :=
  Submodule.Quotient.mk (p := nextStage ℤ U ℤ 0 0) z
private abbrev E := associatedGradedEquiv ℤ U ℤ 0 0 (by decide)
private lemma E_c : E c = y := by
  rw [associatedGradedEquiv_mk]
  change gradeProjection ℤ U ℤ 0 0 (by decide)
    (gradeSection ℤ U ℤ 0 0 (by decide) y) = y
  exact gradeProjection_section ℤ U ℤ 0 0 (by decide) y
private def read : (⋀[ℤ]^0 U) ⊗[ℤ] (⋀[ℤ]^0 ℤ) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (exteriorPower.zeroEquiv ℤ U).toLinearMap
      (exteriorPower.zeroEquiv ℤ ℤ).toLinearMap)
example : read (E c) = 1 ∧ c ≠ 0 := by
  have hv : read (E c) = 1 := by
    rw [E_c]
    change (TensorProduct.lid ℤ ℤ)
      ((TensorProduct.map (exteriorPower.zeroEquiv ℤ U).toLinearMap
        (exteriorPower.zeroEquiv ℤ ℤ).toLinearMap)
        (exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → U) ⊗ₜ[ℤ]
          exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → ℤ))) = 1
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
    change (exteriorPower.zeroEquiv ℤ U
        (exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → U))) •
      (exteriorPower.zeroEquiv ℤ ℤ
        (exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → ℤ))) = (1 : ℤ)
    rw [exteriorPower.zeroEquiv_ιMulti (R := ℤ) (M := U),
      exteriorPower.zeroEquiv_ιMulti (R := ℤ) (M := ℤ), one_smul]
  refine ⟨hv, ?_⟩
  intro h
  have bad := congrArg (fun x : associatedGraded ℤ U ℤ 0 0 => read (E x)) h
  have hE0 : E (0 : associatedGraded ℤ U ℤ 0 0) = 0 := E.toLinearMap.map_zero
  have hr0 : read (0 : (⋀[ℤ]^0 U) ⊗[ℤ] (⋀[ℤ]^0 ℤ)) = (0 : ℤ) := read.map_zero
  have bad' : (1 : ℤ) = 0 :=
    hv.symm.trans (bad.trans ((congrArg read hE0).trans hr0))
  exact one_ne_zero bad'

private abbrev leftWord : ⋀[ℤ]^1 U := exteriorPower.ιMulti ℤ 1 (fun _ => ULift.up (1 : ℤ))
private abbrev rightWord : ⋀[ℤ]^1 ℤ := exteriorPower.ιMulti ℤ 1 (fun _ => (1 : ℤ))
private abbrev leftUnit : ⋀[ℤ]^0 U := exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → U)
private abbrev rightUnit : ⋀[ℤ]^0 ℤ := exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → ℤ)
private abbrev leftIndex : Index 1 := ⟨(1, 0), rfl⟩
private abbrev rightIndex : Index 1 := ⟨(0, 1), rfl⟩
private abbrev mixedIndex : Index 2 := ⟨(1, 1), rfl⟩
private abbrev rawLeft : ⋀[ℤ]^1 (U × ℤ) :=
  exteriorPower.ιMulti ℤ 1 (fun _ => (ULift.up (1 : ℤ), 0))
private abbrev rawRight : ⋀[ℤ]^1 (U × ℤ) :=
  exteriorPower.ιMulti ℤ 1 (fun _ => (0, (1 : ℤ)))
private abbrev rawMixed : ⋀[ℤ]^2 (U × ℤ) :=
  exteriorPower.ιMulti ℤ 2 ![(ULift.up (1 : ℤ), 0), (0, (1 : ℤ))]
private abbrev rawTensor := leftWord ⊗ₜ[ℤ] rightWord

private lemma left_injection :
    injection ℤ U ℤ 1 leftIndex (leftWord ⊗ₜ[ℤ] rightUnit) = rawLeft := by
  apply Subtype.ext
  rw [injection_tmul_val]
  simp only [leftWord, rightUnit, rawLeft, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    ExteriorAlgebra.map_apply_ι, map_one, mul_one] <;> rfl

private lemma right_injection :
    injection ℤ U ℤ 1 rightIndex (leftUnit ⊗ₜ[ℤ] rightWord) = rawRight := by
  apply Subtype.ext
  rw [injection_tmul_val]
  simp only [leftUnit, rightWord, rawRight, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    ExteriorAlgebra.map_apply_ι, map_one, one_mul, mul_one] <;> rfl

private lemma mixed_injection : injection ℤ U ℤ 2 mixedIndex rawTensor = rawMixed := by
  apply Subtype.ext
  rw [injection_tmul_val]
  simp [leftWord, rightWord, rawTensor, rawMixed, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    ExteriorAlgebra.map_apply_ι, Matrix.vecTail]

/-- Equality in the first-weight bound keeps the independently formed left generator. -/
example : (projectionToFiltration ℤ U ℤ 1 1 rawLeft).val = rawLeft := by
  rw [← left_injection, projectionToFiltration_injection, if_pos (by decide : 1 ≤ 1)]

/-- The first-weight-one projection kills the independently formed right generator. -/
example : (projectionToFiltration ℤ U ℤ 1 1 rawRight).val = 0 := by
  rw [← right_injection, projectionToFiltration_injection, if_neg (by decide : ¬ 1 ≤ 0)]

/-- The right generator multiplied by the left coefficient has the ordered mixed word. -/
example : leftBaseMultiply ℤ U ℤ 1 1 leftWord rawRight = rawMixed := by
  have hr : rawRight = exteriorPower.map 1 (LinearMap.inr ℤ U ℤ) rightWord := by
    change exteriorPower.ιMulti ℤ 1 (fun _ => (0, (1 : ℤ))) =
      exteriorPower.map 1 (LinearMap.inr ℤ U ℤ)
        (exteriorPower.ιMulti ℤ 1 (fun _ => (1 : ℤ)))
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  rw [hr, leftBaseMultiply_map_inr]
  exact mixed_injection

private abbrev W := ℤ × U
private abbrev decomposition : W ≃ₗ[ℤ] U × ℤ := LinearEquiv.prodComm ℤ ℤ U
private abbrev transportedClass : transportedAssociatedGraded ℤ U ℤ decomposition 2 1 :=
  transportedMixedClass ℤ U ℤ decomposition 2 1 (by decide) rawTensor
private abbrev transportedReader :=
  transportedAssociatedGradedEquiv ℤ U ℤ decomposition 2 1 (by decide)
private def mixedRead : (⋀[ℤ]^1 U) ⊗[ℤ] (⋀[ℤ]^1 ℤ) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map
      ((ULift.moduleEquiv : U ≃ₗ[ℤ] ℤ).toLinearMap.comp
        (exteriorPower.oneEquiv ℤ U).toLinearMap)
      (exteriorPower.oneEquiv ℤ ℤ).toLinearMap)

private lemma transportedClass_value : transportedReader transportedClass = rawTensor := by
  rw [transportedMixedClass, transportedAssociatedGradedEquiv_mk]
  change gradeProjection ℤ U ℤ 2 1 (by decide)
    ((transportedStageEquiv ℤ U ℤ decomposition 2 1)
      ((transportedStageEquiv ℤ U ℤ decomposition 2 1).symm
        (gradeSection ℤ U ℤ 2 1 (by decide) rawTensor))) = rawTensor
  rw [LinearEquiv.apply_symm_apply]
  exact gradeProjection_section ℤ U ℤ 2 1 (by decide) rawTensor

private lemma mixedRead_raw : mixedRead rawTensor = (1 : ℤ) := by
  change (TensorProduct.lid ℤ ℤ)
    (TensorProduct.map
      ((ULift.moduleEquiv : U ≃ₗ[ℤ] ℤ).toLinearMap.comp
        (exteriorPower.oneEquiv ℤ U).toLinearMap)
      (exteriorPower.oneEquiv ℤ ℤ).toLinearMap (leftWord ⊗ₜ[ℤ] rightWord)) = 1
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  change ((exteriorPower.oneEquiv ℤ U)
      (exteriorPower.ιMulti ℤ 1 (fun _ => ULift.up (1 : ℤ)))).down •
    ((exteriorPower.oneEquiv ℤ ℤ)
      (exteriorPower.ιMulti ℤ 1 (fun _ => (1 : ℤ)))) = (1 : ℤ)
  rw [exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
  rfl

/-- A genuine swapped module decomposition transports the raw mixed tensor to a class
read as one; the class is therefore nonzero, without picking its input through a chart. -/
example : transportedReader transportedClass = rawTensor ∧
    mixedRead (transportedReader transportedClass) = (1 : ℤ) ∧ transportedClass ≠ 0 := by
  have hv : mixedRead (transportedReader transportedClass) = (1 : ℤ) :=
    (congrArg mixedRead transportedClass_value).trans mixedRead_raw
  refine ⟨transportedClass_value, hv, ?_⟩
  intro h
  have bad := congrArg (fun x : transportedAssociatedGraded ℤ U ℤ decomposition 2 1 =>
    mixedRead (transportedReader x)) h
  have he : transportedReader (0 : transportedAssociatedGraded ℤ U ℤ decomposition 2 1) = 0 :=
    transportedReader.toLinearMap.map_zero
  have hm : mixedRead (0 : (⋀[ℤ]^1 U) ⊗[ℤ] (⋀[ℤ]^1 ℤ)) = 0 := mixedRead.map_zero
  exact one_ne_zero (hv.symm.trans (bad.trans ((congrArg mixedRead he).trans hm)))

end ProductFiltrationTests
