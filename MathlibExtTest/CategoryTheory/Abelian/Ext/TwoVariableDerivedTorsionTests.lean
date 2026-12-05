/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FirstVariableNaturality
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.CoefficientReindex
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Data.ZMod.Basic

/-!
# Two-variable derived comparisons on a nonzero third-torsion Ext class

The principal integer quotient by three and coefficient `ZMod 6` give a first
Ext class detected as `1` modulo `3`. The right-derived linear-Hom and projective
first-variable comparisons carry the same actual class. A split injection and
projection between the quotient and its direct sum give nonidentity first-variable
maps; their contravariant pullback recovers this class. Negation on coefficients is
visible as `2` modulo `3`, so the source-change comparison is not an identity.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ModuleCat.RegularElement

namespace TwoVariableDerivedTorsionTests

private instance : Module ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ :=
  Module.compHom _ (Int.castRingHom (ZMod 6)).op

private abbrev C := ModuleCat.{1} ℤᵐᵒᵖ
private abbrev N : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ (ZMod 6)ᵐᵒᵖ
private abbrev M : C := (ModuleCat.uliftFunctor.{1, 0} ℤᵐᵒᵖ).obj N
private instance : Module ℤᵐᵒᵖ M := M.isModule
private abbrev Q : C := quotient.{0, 1} ℤ 3

private theorem regular_three : IsLeftRegular (3 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

private def oneM : M := ULift.up (MulOpposite.op (1 : ZMod 6))
private def reduceRing : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) _

private def detectorAdd : M →+ ULift.{1} (ZMod 3) where
  toFun m := ULift.up (reduceRing m.down.unop)
  map_zero' := by apply ULift.ext; exact reduceRing.map_zero
  map_add' x y := by apply ULift.ext; exact reduceRing.map_add _ _

private theorem detector_action :
    AddCommGrpCat.ofHom (coefficientRightAction ℤ 3 M) ≫
      AddCommGrpCat.ofHom detectorAdd = 0 := by
  apply AddCommGrpCat.ext
  intro m
  apply ULift.ext
  change reduceRing (m.down.unop * (3 : ZMod 6)) = 0
  rw [map_mul]
  have hthree : reduceRing (3 : ZMod 6) = 0 :=
    (map_natCast reduceRing 3).trans (by decide)
  rw [hthree, mul_zero]

private def detector : coefficientRightCokernel ℤ 3 M ⟶
    AddCommGrpCat.of (ULift.{1} (ZMod 3)) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 3 M))
    (AddCommGrpCat.ofHom detectorAdd) detector_action

private def ξ : Ext.{1} Q M 1 :=
  quotientExtOneClass.{0, 1} ℤ M 3 regular_three oneM

private theorem ext_coordinate :
    (detector.hom ((quotientExtOneIso.{0, 1} ℤ M 3 regular_three).hom.hom ξ)).down = 1 := by
  have hξ := quotientExtOneIso_class ℤ M 3 regular_three oneM
  have hπ := cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 3 M))
    (AddCommGrpCat.ofHom detectorAdd) detector_action
  have hd := congrArg
    (fun f : AddCommGrpCat.of M ⟶ AddCommGrpCat.of (ULift.{1} (ZMod 3)) => f.hom oneM) hπ
  change detector.hom
    ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 3 M))).hom oneM) =
      detectorAdd oneM at hd
  exact (congrArg (fun x => (detector.hom x).down) hξ).trans
    ((congrArg ULift.down hd).trans (map_natCast reduceRing 1))

private def extCoordinate : Ext.{1} Q M 1 →+ ZMod 3 :=
  (AddEquiv.ulift : ULift.{1} (ZMod 3) ≃+ ZMod 3).toAddMonoidHom.comp
    (detector.hom.comp (quotientExtOneIso.{0, 1} ℤ M 3 regular_three).hom.hom)

private theorem ξ_nonzero : ξ ≠ 0 := by
  intro h
  have hc : extCoordinate ξ = 1 := ext_coordinate
  have hz : extCoordinate ξ = 0 := (congrArg extCoordinate h).trans extCoordinate.map_zero
  exact (by decide : (1 : ZMod 3) ≠ 0) (hc.symm.trans hz)

private abbrev LF (X : C) := ((linearCoyoneda ℤ C).obj (Opposite.op X)).rightDerived 1
private def E (X : C) : (LF X).obj M ≅
    ((linearExtFunctor ℤ C 1).obj (Opposite.op X)).obj M :=
  (rightDerivedLinearCoyonedaIsoExtFunctorObj ℤ X 1).app M
private def P (X : C) : (LF X).obj M ≅
    ((_root_.Ext ℤ C 1).obj (Opposite.op X)).obj M :=
  (rightDerivedLinearCoyonedaIsoFirstVariableExt ℤ X 1).app M

private def ζ : (LF Q).obj M := (E Q).inv.hom ξ
private def η : ((_root_.Ext ℤ C 1).obj (Opposite.op Q)).obj M := (P Q).hom.hom ζ
private def derivedCoordinate : (LF Q).obj M →+ ZMod 3 :=
  extCoordinate.comp (E Q).hom.hom.toAddMonoidHom

example : extCoordinate ξ = 1 := ext_coordinate
example : ξ ≠ 0 := ξ_nonzero
example : (E Q).hom.hom ζ = ξ := ModuleCat.hom_inv_apply (E Q) ξ

example : derivedCoordinate ζ = 1 := by
  exact (congrArg extCoordinate (ModuleCat.hom_inv_apply (E Q) ξ)).trans ext_coordinate

example : ζ ≠ 0 := by
  intro h
  have hz := (congrArg (E Q).hom.hom h).trans (E Q).hom.hom.map_zero
  exact ξ_nonzero ((ModuleCat.hom_inv_apply (E Q) ξ).symm.trans hz)

example :
    ((firstVariableLinearExtIso ℤ Q 1).hom.app M).hom η = ξ := by
  have h := rightDerivedLinearCoyonedaIsoFirstVariableExt_hom_comp ℤ Q M 1
  have hx := congrArg (fun f => f.hom ζ) h
  change ((firstVariableLinearExtIso ℤ Q 1).hom.app M).hom η = (E Q).hom.hom ζ at hx
  exact hx.trans (ModuleCat.hom_inv_apply (E Q) ξ)

private abbrev QQ := Q ⊞ Q
private def inclusion : Q ⟶ QQ := biprod.inl
private def projection : QQ ⟶ Q := biprod.fst
private theorem retraction : inclusion ≫ projection = 𝟙 Q := biprod.inl_fst

private def firstPull {X Y : C} (f : X ⟶ Y) :=
  ((linearExtFunctor ℤ C 1).map f.op).app M
private def ξPair : ((linearExtFunctor ℤ C 1).obj (Opposite.op QQ)).obj M :=
  (firstPull projection).hom ξ
private def ζPair : (LF QQ).obj M := (E QQ).inv.hom ξPair

private theorem pull_retract : firstPull projection ≫ firstPull inclusion = 𝟙 _ := by
  have h := (linearExtFunctor ℤ C 1).map_comp projection.op inclusion.op
  have hr : projection.op ≫ inclusion.op = 𝟙 (Opposite.op Q) :=
    congrArg Quiver.Hom.op retraction
  have hh := (h.symm.trans
    ((congrArg (linearExtFunctor ℤ C 1).map hr).trans
      ((linearExtFunctor ℤ C 1).map_id (Opposite.op Q))))
  exact congrArg (fun t => t.app M) hh

private theorem ξPair_recovered : (firstPull inclusion).hom ξPair = ξ := by
  have h := congrArg (fun f => f.hom ξ) pull_retract
  change (firstPull inclusion).hom ((firstPull projection).hom ξ) = ξ at h
  exact h

example : ξPair ≠ 0 := by
  intro h
  have hz := (congrArg (firstPull inclusion).hom h).trans (firstPull inclusion).hom.map_zero
  exact ξ_nonzero (ξPair_recovered.symm.trans hz)

private def derivedPull {X Y : C} (f : X ⟶ Y) :=
  (NatTrans.rightDerived ((linearCoyoneda ℤ C).map f.op) 1).app M

private theorem derived_pair_recovered : (derivedPull inclusion).hom ζPair = ζ := by
  have h := congrArg (fun t => t.app M)
    (rightDerivedLinearCoyonedaIsoExtFunctorObj_hom_naturality_first ℤ inclusion 1)
  have hx := congrArg (fun f => f.hom ζPair) h
  change (E Q).hom.hom ((derivedPull inclusion).hom ζPair) =
    (firstPull inclusion).hom ((E QQ).hom.hom ζPair) at hx
  have he := ModuleCat.hom_inv_apply (E QQ) ξPair
  have hc := hx.trans ((congrArg (firstPull inclusion).hom he).trans ξPair_recovered)
  exact (ModuleCat.inv_hom_apply (E Q) ((derivedPull inclusion).hom ζPair)).symm.trans
    (congrArg (E Q).inv.hom hc)

example : (derivedPull inclusion).hom ζPair = ζ := derived_pair_recovered

example : derivedCoordinate ((derivedPull inclusion).hom ζPair) = 1 := by
  rw [derived_pair_recovered]
  exact (congrArg extCoordinate (ModuleCat.hom_inv_apply (E Q) ξ)).trans ext_coordinate

example :
    (((_root_.Ext ℤ C 1).map inclusion.op).app M).hom ((P QQ).hom.hom ζPair) = η := by
  have h := congrArg (fun t => t.app M)
    (rightDerivedLinearCoyonedaIsoFirstVariableExt_hom_naturality_first ℤ inclusion 1)
  have hx := congrArg (fun f => f.hom ζPair) h
  change (P Q).hom.hom ((derivedPull inclusion).hom ζPair) =
    (((_root_.Ext ℤ C 1).map inclusion.op).app M).hom ((P QQ).hom.hom ζPair) at hx
  exact hx.symm.trans (congrArg (P Q).hom.hom derived_pair_recovered)

private def negateIdentity : (𝟭 C) ≅ (𝟭 C) where
  hom := { app X := -𝟙 X, naturality := by intro X Y f; simp }
  inv := { app X := -𝟙 X, naturality := by intro X Y f; simp }
  hom_inv_id := by ext X; simp
  inv_hom_id := by ext X; simp

private theorem identityExact (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map (𝟭 C)).ShortExact := by simpa using hS

private abbrev T := ((linearCoyoneda ℤ C).obj (Opposite.op Q)).rightDerivedDeltaFunctor
private def deltaNegation :=
  CohomologicalDeltaFunctor.precomposeChangeIso (𝟭 C) (𝟭 C)
    identityExact identityExact negateIdentity T
private def pulledNegation :=
  CohomologicalDeltaFunctor.precomposeComparisonIso (𝟭 C) identityExact
    (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation

example :
    (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app M =
      (LF Q).map (-𝟙 M) := by
  have h := CohomologicalDeltaFunctor.precomposeComparisonIso_hom_app_app
    (𝟭 C) identityExact (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation 1 M
  have hchange := congrArg (fun t => t.app M)
    (CohomologicalDeltaFunctor.precomposeChangeIso_hom_app
      (𝟭 C) (𝟭 C) identityExact identityExact negateIdentity T 1)
  exact h.trans hchange

private theorem negative_coordinate : derivedCoordinate (-ζ) = (2 : ZMod 3) := by
  rw [map_neg]
  have h : derivedCoordinate ζ = 1 :=
    (congrArg extCoordinate (ModuleCat.hom_inv_apply (E Q) ξ)).trans ext_coordinate
  rw [h]
  decide

example :
    derivedCoordinate
      (((CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app M).hom ζ) = 2 := by
  rw [show (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app M =
      (LF Q).map (-𝟙 M) by
    have h := CohomologicalDeltaFunctor.precomposeComparisonIso_hom_app_app
      (𝟭 C) identityExact (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation 1 M
    have hchange := congrArg (fun t => t.app M)
      (CohomologicalDeltaFunctor.precomposeChangeIso_hom_app
        (𝟭 C) (𝟭 C) identityExact identityExact negateIdentity T 1)
    exact h.trans hchange]
  rw [(LF Q).map_neg, (LF Q).map_id]
  exact negative_coordinate

example : -ζ ≠ ζ := by
  intro h
  have htwo := congrArg derivedCoordinate h
  have hone : derivedCoordinate ζ = 1 :=
    (congrArg extCoordinate (ModuleCat.hom_inv_apply (E Q) ξ)).trans ext_coordinate
  rw [negative_coordinate, hone] at htwo
  exact (by decide : (2 : ZMod 3) ≠ 1) htwo

private abbrev MM := M ⊞ M
private def coefficientInclusion : M ⟶ MM := biprod.inl
private def coefficientProjection : MM ⟶ M := biprod.fst
private theorem coefficient_retraction : coefficientInclusion ≫ coefficientProjection = 𝟙 M :=
  biprod.inl_fst
private def ζDouble : (LF Q).obj MM := ((LF Q).map coefficientInclusion).hom ζ

private theorem derived_coefficient_retraction :
    ((LF Q).map coefficientProjection).hom ζDouble = ζ := by
  have h := (LF Q).map_comp coefficientInclusion coefficientProjection
  have hi := (congrArg (LF Q).map coefficient_retraction).trans ((LF Q).map_id M)
  have hp := h.symm.trans hi
  have hx := congrArg (fun f => f.hom ζ) hp
  change ((LF Q).map coefficientProjection).hom
    (((LF Q).map coefficientInclusion).hom ζ) = ζ at hx
  exact hx

example : ζDouble ≠ 0 := by
  intro h
  have hz := (congrArg ((LF Q).map coefficientProjection).hom h).trans
    ((LF Q).map coefficientProjection).hom.map_zero
  have hζ : ζ ≠ 0 := by
    intro e
    have he := (congrArg (E Q).hom.hom e).trans (E Q).hom.hom.map_zero
    exact ξ_nonzero ((ModuleCat.hom_inv_apply (E Q) ξ).symm.trans he)
  exact hζ (derived_coefficient_retraction.symm.trans hz)

example : derivedCoordinate (((LF Q).map coefficientProjection).hom ζDouble) = 1 := by
  rw [derived_coefficient_retraction]
  exact (congrArg extCoordinate (ModuleCat.hom_inv_apply (E Q) ξ)).trans ext_coordinate

example :
    (LF Q).map coefficientInclusion ≫
        (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app MM =
      (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app M ≫
        (LF Q).map coefficientInclusion := by
  exact CohomologicalDeltaFunctor.precomposeComparisonIso_hom_naturality
    (𝟭 C) identityExact (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation
    1 coefficientInclusion

example :
    (LF Q).map coefficientProjection ≫
        (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app M =
      (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom 1).app MM ≫
        (LF Q).map coefficientProjection := by
  exact CohomologicalDeltaFunctor.precomposeComparisonIso_hom_naturality
    (𝟭 C) identityExact (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation
    1 coefficientProjection

example :
    derivedCoordinate (((LF Q).map coefficientProjection).hom (-ζDouble)) = (2 : ZMod 3) := by
  rw [map_neg, derived_coefficient_retraction]
  exact negative_coordinate

example :
    (P Q).hom ≫ (firstVariableLinearExtIso ℤ Q 1).hom.app M = (E Q).hom :=
  rightDerivedLinearCoyonedaIsoFirstVariableExt_hom_comp ℤ Q M 1

example :
    CohomologicalDeltaFunctor.precomposeChangeHom (𝟭 C) (𝟭 C) identityExact identityExact
        (negateIdentity.hom ≫ negateIdentity.hom) T =
      CohomologicalDeltaFunctor.precomposeChangeHom (𝟭 C) (𝟭 C) identityExact identityExact
        negateIdentity.hom T ≫
      CohomologicalDeltaFunctor.precomposeChangeHom (𝟭 C) (𝟭 C) identityExact identityExact
        negateIdentity.hom T :=
  CohomologicalDeltaFunctor.precomposeChangeHom_comp (𝟭 C) (𝟭 C) (𝟭 C)
    identityExact identityExact identityExact negateIdentity.hom negateIdentity.hom T

example :
    CohomologicalDeltaFunctor.precomposeChangeHom (𝟭 C) (𝟭 C) identityExact identityExact
        (𝟙 (𝟭 C)) T = 𝟙 (CohomologicalDeltaFunctor.precompose (𝟭 C) identityExact T) :=
  CohomologicalDeltaFunctor.precomposeChangeHom_id (𝟭 C) identityExact T

private abbrev regularModule : C := rightRegular.{0, 1} ℤ
private def tripleInjection : regularModule ⟶ regularModule :=
  leftMultiplication.{0, 1} ℤ 3
private instance : Mono tripleInjection :=
  (leftMultiplication_mono_iff.{0, 1} ℤ 3).2 regular_three
private def coefficientSequence : ShortComplex C := ShortComplex.cokernelSequence tripleInjection
private theorem coefficientSequence_exact : coefficientSequence.ShortExact := by
  letI : Mono coefficientSequence.f := by
    change Mono tripleInjection
    infer_instance
  letI : Epi coefficientSequence.g := by
    change Epi (cokernel.π tripleInjection)
    infer_instance
  exact { exact := ShortComplex.cokernelSequence_exact tripleInjection }

example : tripleInjection.hom (ULift.up (MulOpposite.op (1 : ℤ))) ≠ 0 := by
  intro h
  have hz := congrArg (fun x : regularModule => x.down.unop) h
  change (3 : ℤ) = 0 at hz
  exact (by decide : (3 : ℤ) ≠ 0) hz

example : coefficientSequence.ShortExact := coefficientSequence_exact

example (q : ℕ) :
    (T.connecting q).app
        ⟨coefficientSequence.map ((𝟭 C) ⋙ (𝟭 C)),
          CohomologicalDeltaFunctor.precomposeCompShortExact (𝟭 C) (𝟭 C)
            identityExact identityExact coefficientSequence coefficientSequence_exact⟩ ≫
        (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom (q + 1)).app
          coefficientSequence.X₁ =
      (CohomologicalDeltaFunctor.Hom.app pulledNegation.hom q).app coefficientSequence.X₃ ≫
        (T.connecting q).app
          ⟨coefficientSequence.map ((𝟭 C) ⋙ (𝟭 C)),
            CohomologicalDeltaFunctor.precomposeCompShortExact (𝟭 C) (𝟭 C)
              identityExact identityExact coefficientSequence coefficientSequence_exact⟩ :=
  CohomologicalDeltaFunctor.precomposeComparisonIso_connecting (𝟭 C) identityExact
    (𝟭 C) (𝟭 C) identityExact identityExact T T deltaNegation q
    coefficientSequence coefficientSequence_exact

end TwoVariableDerivedTorsionTests
