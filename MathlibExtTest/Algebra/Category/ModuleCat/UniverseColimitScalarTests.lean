/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

import MathlibExt.Algebra.Category.ModuleCat.UliftColimits
import MathlibExt.Algebra.Category.ModuleCat.FilteredColimitKernel
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import MathlibExt.Algebra.Category.ModuleCat.UliftRestrictionNaturality
import MathlibExt.Algebra.Category.ModuleCat.Length
import MathlibExt.Algebra.Category.ModuleCat.LocalizationUnderSurjection
import MathlibExt.Algebra.Category.ModuleCat.AB4Star
import MathlibExt.Algebra.Category.ModuleCat.CapLadderEvaluationData
import MathlibExt.Algebra.Category.ModuleCat.Noetherian
import MathlibExt.Algebra.Category.ModuleCat.ForgetCorepresentable
import MathlibExt.Algebra.Homology.LocallyFiniteScalarDetection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Algebra.Rat
import MathlibExtTest.Algebra.Category.ModuleCat.ExactFilteredColimitsIndependentUniverses
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.Algebra.Ring.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Carrier lifting of a nonzero filtered colimit and scalar length

A universe-one scalar ring acts on a universe-zero torsion/integer module. The non-surjective
sequence doubles the integer coordinate and retains torsion. The inverse colimit comparison
for the universe lift sends a genuinely nonzero lifted injection back to the lifted original
injection. A separate matrix-ring reduction tests composition length with a noncommutative
base ring; localization and support comparisons use an actual quotient coefficient module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace MathlibExtTest.UniverseColimitScalar

namespace LargeScalars

open MathlibExtTest.ExactFilteredModuleColimits

private abbrev U : ModuleCat.{0} Scalar ⥤ ModuleCat.{1} Scalar :=
  ModuleCat.uliftFunctor.{1, 0} Scalar
private abbrev E := preservesColimitIso U diagram
private abbrev sourcePoint : ↑(colimit diagram : ModuleCat.{0} Scalar) :=
  (colimit.ι diagram 0).hom one
private abbrev liftedPoint : ↑(colimit (diagram ⋙ U) : ModuleCat.{1} Scalar) :=
  (colimit.ι (diagram ⋙ U) 0).hom (ULift.up one)

example : PreservesColimitsOfSize.{0, 0} U := inferInstance

example : ¬ IsIso step := step_not_isIso

private lemma inverse_point : E.inv.hom liftedPoint = ULift.up sourcePoint := by
  have h := ConcreteCategory.congr_hom (ι_preservesColimitIso_inv U diagram 0) (ULift.up one)
  exact h

example : E.inv.hom liftedPoint = ULift.up sourcePoint := inverse_point

example : ((U.map (colimit.desc diagram detectingCocone)).hom
    (E.inv.hom liftedPoint)).down = (1 : ZMod 4) := by
  rw [inverse_point]
  exact detect_native_colimit_one

example : liftedPoint ≠ 0 := by
  intro h
  have hi := congrArg E.inv.hom h
  have hs : ULift.up sourcePoint = (0 : U.obj (colimit diagram)) :=
    inverse_point.symm.trans (hi.trans E.inv.hom.map_zero)
  exact native_colimit_one_nonzero (congrArg ULift.down hs)

example : (E.hom.hom (E.inv.hom liftedPoint)) = liftedPoint :=
  ConcreteCategory.congr_hom E.inv_hom_id liftedPoint

example : (ModuleCat.uliftFunctorForget₂AddCommGrpIso.{1, 0} Scalar).hom.app M
    (ULift.up one) = ULift.up one :=
  (ModuleCat.uliftFunctorForget₂AddCommGrpIso_apply.{1, 0} Scalar M (ULift.up one)).1

example : ((ModuleCat.restrictScalarsUliftIso.{0, 1, 0, 1} evaluation).hom.app
    (ModuleCat.of ℤ ℤ)).hom (ULift.up (7 : ℤ)) = ULift.up (7 : ℤ) :=
  ModuleCat.restrictScalarsUliftIso_hom_apply evaluation (ModuleCat.of ℤ ℤ) (ULift.up (7 : ℤ))

end LargeScalars

namespace MatrixLength

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 6)
private abbrev reduction : R →+* S := (Int.castRingHom (ZMod 6)).mapMatrix
private abbrev M : ModuleCat S := ModuleCat.of S S

private lemma reduction_surjective : Function.Surjective reduction := by
  classical
  intro a
  choose b hb using fun i j => ZMod.intCast_surjective (a i j)
  refine ⟨b, ?_⟩
  apply Matrix.ext
  intro i j
  exact hb i j

example : Module.length R ((ModuleCat.restrictScalars reduction).obj M) =
    Module.length S M :=
  ModuleCat.restrictScalars_length_eq reduction reduction_surjective M

example : (Matrix.single 0 1 1 : R) * (Matrix.single 1 0 1 : R) ≠
    (Matrix.single 1 0 1 : R) * (Matrix.single 0 1 1 : R) := by
  intro h
  have hc := congrArg (fun a : R => a 0 0) h
  simp at hc

example : reduction (Matrix.single 0 1 (7 : ℤ)) = Matrix.single 0 1 (1 : ZMod 6) := by
  apply Matrix.ext
  intro i j
  simp only [reduction, RingHom.mapMatrix_apply, Matrix.single, Matrix.of_apply]
  split_ifs <;> norm_num

end MatrixLength

namespace QuotientSupport

private abbrev R := ℤ
private abbrev S := ZMod 2
private abbrev f : R →+* S := Int.castRingHom S
private abbrev M : ModuleCat S := ModuleCat.of S S
private abbrev p : PrimeSpectrum S := ⟨⊥, inferInstance⟩
private lemma f_surjective : Function.Surjective f := ZMod.intCast_surjective

example : Module.support R ((ModuleCat.restrictScalars f).obj M) =
    PrimeSpectrum.comap f '' Module.support S M :=
  ModuleCat.support_restrictScalars_of_surjective f f_surjective M

example : PrimeSpectrum.comap f p ∈ Module.support R ((ModuleCat.restrictScalars f).obj M) ↔
    p ∈ Module.support S M :=
  ModuleCat.mem_support_restrictScalars_comap f f_surjective p M

example : Module.length (Localization.AtPrime (p.asIdeal.comap f))
      (LocalizedModule.AtPrime (p.asIdeal.comap f) ((ModuleCat.restrictScalars f).obj M)) =
    Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule.AtPrime p.asIdeal M) :=
  ModuleCat.localizedQuotientModuleLength f f_surjective p.asIdeal M

example : PrimeSpectrum.comap f p ∈ Module.support R ((ModuleCat.restrictScalars f).obj M) := by
  apply (ModuleCat.mem_support_restrictScalars_comap f f_surjective p M).mpr
  have hs : Module.support S M = Set.univ := Module.support_of_isTorsionFree (R := S) (M := M)
  rw [hs]
  exact Set.mem_univ p

example : RingHom.ker f ≤ Module.annihilator R ((ModuleCat.restrictScalars f).obj M) :=
  ModuleCat.ker_le_annihilator_restrictScalars f M

example : f (7 : ℤ) = (1 : S) := by decide

end QuotientSupport

namespace OrdinaryModules

private abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private instance : HasLimitsOfSize.{1, 1} (ModuleCat.{1} ℤ) :=
  ModuleCat.hasLimitsOfSize.{1, 1, 1, 0} (R := ℤ)

example : AB4Star (ModuleCat.{1} ℤ) := ModuleCat.ab4StarOfAnyUniverse ℤ

example : Module.Finite ℤ Z ↔ IsNoetherianObject Z :=
  ModuleCat.finite_iff_isNoetherianObject Z

example : IsNoetherianObject Z :=
  (ModuleCat.isNoetherianObject_iff_isNoetherian Z).mpr inferInstance

example : (ModuleCat.regularHomEquiv ℤ ℤ Z).symm (7 : ℤ) (3 : ℤ) = (21 : ℤ) := by
  rw [ModuleCat.regularHomEquiv_symm_apply_apply]
  change (3 : ℤ) * (7 : ℤ) = (21 : ℤ)
  norm_num

private abbrev DZ : ℕ ⥤ ModuleCat ℤ := (Functor.const ℕ).obj Z

example (x : ↑(colimit DZ : ModuleCat ℤ)) :
    colimMap (𝟙 DZ) x = 0 ↔ colimMap (-𝟙 DZ) x = 0 :=
  ModuleCat.colimMap_apply_eq_zero_iff_of_app (𝟙 DZ) (-𝟙 DZ)
    (fun _ y => by
      change y = 0 ↔ -y = 0
      exact neg_eq_zero.symm) x

private abbrev WQ : ModuleCat.{1} ℚ := ModuleCat.of ℚ (ULift.{1} ℚ)

example : Mono (((2 : ℚ) ^ 3 - 2) • 𝟙 WQ) :=
  ModuleCat.mono_smul_id_of_isSMulRegular WQ _
    ((two_pow_sub_two_isUnit ℚ 3 (by decide)).isSMulRegular WQ)

example : ((((2 : ℚ) ^ 3 - 2) • 𝟙 WQ).hom (ULift.up (2 : ℚ))) =
    ULift.up (12 : ℚ) := by
  change ULift.up (((2 : ℚ) ^ 3 - 2) * 2) = ULift.up (12 : ℚ)
  norm_num

end OrdinaryModules

namespace CapEvaluation

private abbrev S := ZMod 6
private abbrev V : ModuleCat S := ModuleCat.of S S
private def ladder : ModuleCat.CapLadderEvaluationData S where
  cohomology _ := V
  homology _ := V
  cupStep _ := 𝟙 V
  capStep _ := (5 : S) • 𝟙 V
  pairing j := ModuleCat.ofHom ((5 : S) ^ j • (TensorProduct.lid S S).toLinearMap)
  power _ := 1
  homologyElement _ := 1
  scalar _ := 5
  power_succ _ := rfl
  pairing_step := by
    intro j a b
    change (5 : S) ^ (j + 1) * (a * b) = (5 : S) ^ j * (a * (5 * b))
    rw [pow_succ]
    ring
  cap_homologyElement _ := rfl
  pairing_zero := by
    change (5 : S) ^ 0 * (1 * 1) = 1
    norm_num

private def fiveUnit : Sˣ := ⟨5, 5, by decide, by decide⟩

example : (ladder.capStep 0).hom (1 : S) = (5 : S) := by rfl

example : (ladder.pairing 3).hom ((1 : S) ⊗ₜ[S] (1 : S)) = (5 : S) := by
  change (5 : S) ^ 3 * (1 * 1) = 5
  decide

example : (ladder.pairing 3).hom (ladder.power 3 ⊗ₜ[S] ladder.homologyElement 3) =
    ∏ i ∈ Finset.range 3, ladder.scalar i := ladder.pairing_power_homologyElement 3

example : IsUnit ((ladder.pairing 3).hom
    (ladder.power 3 ⊗ₜ[S] ladder.homologyElement 3)) :=
  ladder.isUnit_pairing_power_homologyElement 3 (fun _ _ => ⟨fiveUnit, rfl⟩)

end CapEvaluation

end MathlibExtTest.UniverseColimitScalar
