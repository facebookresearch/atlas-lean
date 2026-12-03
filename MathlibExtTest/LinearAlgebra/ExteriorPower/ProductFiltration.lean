/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration
import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration.RelativeProjection
import MathlibExt.LinearAlgebra.ExteriorPower.Projective
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-!
# Native stage quotients and a nonzero degree-zero class

The explicit quotient parameter is used from a downstream module after
opening the ProductFiltration scope. The same test covers the transported
quotient. An integral lifted factor and an ordinary integral factor give a
degree-zero class detected as one. The first excess stage and the
degree-zero kernel of exterior projection vanish.
-/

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
end ProductFiltrationTests
