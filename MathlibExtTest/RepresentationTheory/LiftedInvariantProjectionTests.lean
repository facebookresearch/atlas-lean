/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.LiftedRankOneInvariants
import MathlibExt.RepresentationTheory.EnoughInjectives
import MathlibExt.RepresentationTheory.FiniteIndexInjectives
import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecompositionNaturality
import Mathlib.Data.ZMod.Basic

/-!
# Lifted invariant vectors under positive and negative projections

The scalar ring and group are small; the coefficient carrier lives one
universe higher. The actual rank-one Hom reader evaluates at ULift(1).
Projection is nonzero and noninvertible, and its negative gives (3,0)
instead of (1,0) on the preformed vector (1,1). Chosen injective resolutions
and finite-index restriction use the same coefficient category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace LiftedInvariantProjectionTests

private abbrev R := ZMod 4
private abbrev G := Multiplicative (ZMod 4)
private abbrev V := ULift.{1} (R × R)
private abbrev M : Rep.{1} R G := Rep.trivial R G V
private abbrev N : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : R))
private def u : V := ULift.up (1, 1)
private def w : V := ULift.up (0, 1)
private def pLinear : V →ₗ[R] V where
  toFun x := ULift.up (x.down.1, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
private def p : M ⟶ M := Rep.ofHom ⟨pLinear, fun _ => rfl⟩
private def invariantUnit : M.ρ.invariants := ⟨u, fun _ => rfl⟩
private def homUnit : Rep.liftedRankOne (k := R) (G := G) ⟶ M :=
  Rep.invariantsLiftedHomLinearEquiv M invariantUnit
private def reader (f : Rep.liftedRankOne (k := R) (G := G) ⟶ M) : R × R :=
  (f.hom (ULift.up (1 : R))).down

private theorem homUnit_value : reader homUnit = (1, 1) := by
  change ((1 : R) • u).down = (1, 1)
  rw [one_smul]
  rfl
private theorem positive_value : reader (homUnit ≫ p) = (1, 0) := by
  change (pLinear ((1 : R) • u)).down = (1, 0)
  rw [one_smul]
  rfl
private theorem negative_value : reader (homUnit ≫ (-p)) = (3, 0) := by
  change (-pLinear ((1 : R) • u)).down = (3, 0)
  rw [one_smul]
  decide
private theorem p_not_mono : ¬ Mono p := by
  intro h
  let : Mono p := h
  have hi := (Rep.mono_iff_injective p).1 inferInstance
  have hw : p.hom w = p.hom 0 := rfl
  have he := hi hw
  have hz : w.down = (0 : V).down := congrArg ULift.down he
  exact (by decide : (0, 1 : R × R) ≠ 0) hz
private theorem p_not_iso : ¬ IsIso p := by
  intro h
  let : IsIso p := h
  exact p_not_mono inferInstance
private theorem homUnit_nonzero : homUnit ≠ 0 := by
  intro hz
  have h := congrArg reader hz
  rw [homUnit_value] at h
  change (1, 1 : R × R) = 0 at h
  exact (by decide : (1, 1 : R × R) ≠ 0) h

private def I : InjectiveResolution M := InjectiveResolution.of M
private def endpoint : I.cocomplex.X 0 := (I.ι.f 0).hom u
private theorem endpoint_nonzero : endpoint ≠ 0 := by
  intro hz
  have hi := (Rep.mono_iff_injective (I.ι.f 0)).1 inferInstance
  have hu : u = 0 := hi (hz.trans (I.ι.f 0).hom.map_zero.symm)
  have h : (1, 1 : R × R) = 0 := congrArg ULift.down hu
  exact (by decide : (1, 1 : R × R) ≠ 0) h
private abbrev F : Rep.{1} R G ⥤ Rep.{1} R N := Rep.resFunctor N.subtype
private def restrictedI : InjectiveResolution (F.obj M) := Functor.mapInjectiveResolution F I

example : reader homUnit = (1, 1) := homUnit_value
example : reader (homUnit ≫ p) = (1, 0) := positive_value
example : reader (homUnit ≫ (-p)) = (3, 0) := negative_value
example : reader (homUnit ≫ (-p)) ≠ reader (homUnit ≫ p) ∧
    reader (homUnit ≫ (-p)) ≠ 0 := by
  rw [negative_value, positive_value]
  exact ⟨by decide, by decide⟩
example : homUnit ≠ 0 ∧ ¬ IsIso p := ⟨homUnit_nonzero, p_not_iso⟩
example : Rep.invariantsLiftedHomLinearEquiv M
    ((Rep.invariantsFunctor R G).map p invariantUnit) = homUnit ≫ p :=
  Rep.invariantsLiftedHomIso_coefficient p invariantUnit
example : Rep.invariantsLiftedHomLinearEquiv M
    ((Rep.invariantsFunctor R G).map (-p) invariantUnit) = homUnit ≫ (-p) :=
  Rep.invariantsLiftedHomIso_coefficient (-p) invariantUnit
example : endpoint ≠ 0 := endpoint_nonzero
example (n : ℕ) : Injective (restrictedI.cocomplex.X n) := restrictedI.injective n

example : ((F ⋙ Rep.invariantsFunctor R N).rightDerived 1).map p ≫
    (Functor.rightDerivedCompIsoOfPreservesInjectiveObjects F (Rep.invariantsFunctor R N) M 1).hom =
      (Functor.rightDerivedCompIsoOfPreservesInjectiveObjects F (Rep.invariantsFunctor R N) M 1).hom ≫
        ((Rep.invariantsFunctor R N).rightDerived 1).map (F.map p) :=
  Functor.rightDerivedCompIsoOfPreservesInjectiveObjects_naturality F (Rep.invariantsFunctor R N) p 1

end LiftedInvariantProjectionTests
