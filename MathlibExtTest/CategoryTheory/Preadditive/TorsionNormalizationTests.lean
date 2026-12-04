/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Preadditive.TorsionNormalization
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Triangular normalization with mixed torsion coefficients

The inclusion sends the residue unit modulo two to two modulo four,
and the projection sends the residue unit modulo four to one modulo two.
Their coefficient carriers have independent heights. Only the modulo-two
object is killed by two, so both source and target sign laws are tested
without assuming characteristic two for the whole module category.
-/

open CategoryTheory CategoryTheory.Preadditive

noncomputable section

namespace TorsionNormalizationTests

private abbrev C := ModuleCat.{4} ℤ
private abbrev A : C := ModuleCat.of ℤ (ULift.{4} (ULift.{2} (ZMod 2)))
private abbrev B : C := ModuleCat.of ℤ (ULift.{4} (ZMod 4))

private def twiceCast : ℤ →+ ZMod 4 :=
  (2 : ℤ) • Int.castAddHom (ZMod 4)

private def includeAdd : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨twiceCast, by
    change (2 : ℤ) • (2 : ZMod 4) = 0
    rw [zsmul_eq_mul]
    exact (by decide : (2 : ZMod 4) * (2 : ZMod 4) = 0)⟩

private def inclusion : A ⟶ B := ModuleCat.ofHom
  (ULift.moduleEquiv.symm.toLinearMap.comp
    (includeAdd.toIntLinearMap.comp
      (ULift.moduleEquiv.toLinearMap.comp ULift.moduleEquiv.toLinearMap)))

private def projectAdd : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def project : B ⟶ A := ModuleCat.ofHom
  (ULift.moduleEquiv.symm.toLinearMap.comp
    (ULift.moduleEquiv.symm.toLinearMap.comp
      (projectAdd.toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)))

private lemma killed : IsKilledBy A 2 := by
  change (2 : ℕ) • (𝟙 A : A ⟶ A) = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  apply ULift.ext
  change (2 : ℕ) • x.down.down = 0
  rw [nsmul_eq_mul]
  rw [show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

/-- The inclusion is formed independently and has nonzero value two modulo four. -/
example : (inclusion.hom (ULift.up (ULift.up (1 : ZMod 2)))).down = (2 : ZMod 4) := by
  change includeAdd (1 : ZMod 2) = (2 : ZMod 4)
  have h := ZMod.lift_coe 2
    (⟨twiceCast, by
      change (2 : ℤ) • (2 : ZMod 4) = 0
      rw [zsmul_eq_mul]
      exact (by decide : (2 : ZMod 4) * (2 : ZMod 4) = 0)⟩) (1 : ℤ)
  change includeAdd ((1 : ℤ) : ZMod 2) = twiceCast 1 at h
  exact h.trans (by rfl)

/-- Source normalization fixes the actual inclusion in every degree. -/
example (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationSign n • inclusion = inclusion :=
  killed.normalization_sign_hom_source inclusion n

/-- The projection is a nonzero morphism into the object killed by two. -/
example : (project.hom (ULift.up (1 : ZMod 4))).down.down = (1 : ZMod 2) := by
  change projectAdd (1 : ZMod 4) = (1 : ZMod 2)
  exact map_one (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

/-- Target normalization fixes the actual projection in every degree. -/
example (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationSign n • project = project :=
  killed.normalization_sign_hom_target project n

/-- The scalar automorphism is the identity on the modulo-two object. -/
example (n : ℕ) :
    ProjectiveResolution.acyclicResolutionNormalizationIso A n = Iso.refl A :=
  killed.normalization_iso_eq_refl n

/-- The ambient module category still contains an object not killed by two. -/
example : ¬ IsKilledBy B 2 := by
  intro h
  have hx := congrArg
    (fun f : B ⟶ B => (f.hom (ULift.up (1 : ZMod 4))).down) h
  change (2 : ZMod 4) = 0 at hx
  exact (by decide : (2 : ZMod 4) ≠ 0) hx

end TorsionNormalizationTests
