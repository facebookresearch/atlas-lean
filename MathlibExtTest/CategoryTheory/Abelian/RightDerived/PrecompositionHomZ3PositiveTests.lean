/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExtTest.CategoryTheory.Abelian.RightDerived.HomZ3PositiveFixture
import MathlibExt.CategoryTheory.Abelian.RightDerived.PrecompositionNormalization
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.Tactic

/-!
# A positive connecting class under exact universe-lift precomposition

Universe lift carries the nonsplit multiplication-three row to a row of larger modules.
The quotient identity gives a nonzero degree-one boundary for Hom from the lifted coefficient.
The native precomposition comparison sends that already-formed boundary to the boundary of
the transported quotient identity. Multiplication by two changes this order-three class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomZ3PositiveFixture
open CategoryTheory.Functor.RightDerived

namespace PrecompositionHomZ3PositiveTests

private abbrev D := ModuleCat.{1} ℤ
private abbrev T : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev liftedQ := T.obj Q
private abbrev liftedZ := T.obj Z
private abbrev B : D ⥤ AddCommGrpCat.{1} := preadditiveCoyoneda.obj (Opposite.op liftedQ)
private abbrev A := T ⋙ B
private def coefficientIso : A ≅ T ⋙ B := Iso.refl A

private theorem lifted_hom_integer_zero (f : liftedQ ⟶ liftedZ) : f = 0 := by
  ext x
  have hthree : (3 : ℕ) • x = 0 := by
    apply ULift.ext
    change (3 : ℕ) • x.down = 0
    rw [nsmul_eq_mul]
    change (3 : ZMod 3) * (x.down : ZMod 3) = 0
    rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]
  have hvalue : (3 : ℕ) • f.hom x = 0 := by rw [← map_nsmul, hthree, map_zero]
  have hdown : (3 : ℕ) • (f.hom x).down = 0 := congrArg ULift.down hvalue
  apply ULift.ext
  exact (smul_eq_zero.mp hdown).resolve_left (by norm_num)

private theorem source_integer_isZero : IsZero (A.obj Z) := by
  rw [IsZero.iff_id_eq_zero]
  apply AddCommGrpCat.ext
  intro f
  change f = 0
  exact lifted_hom_integer_zero f

private theorem source_zero_integer_isZero : IsZero ((A.rightDerived 0).obj Z) :=
  (Iso.isZero_iff (A.rightDerivedZeroIsoSelf.app Z)).2 source_integer_isZero

private def sourceIdentity : (A.rightDerived 0).obj Q :=
  (A.toRightDerivedZero.app Q).hom (show A.obj Q from 𝟙 liftedQ)

private def sourceBoundary : (A.rightDerived 0).obj Q ⟶ (A.rightDerived 1).obj Z :=
  (A.rightDerivedConnecting 0).app ⟨S, shortExact⟩

private instance sourceBoundary_mono : Mono sourceBoundary := by
  obtain ⟨w, h⟩ := RightDerivedDelta.RDexact_C A 0 S shortExact
    (injectiveResolution Z) (injectiveResolution Q)
  exact h.mono_g (source_zero_integer_isZero.eq_of_src _ _)

private theorem sourceIdentity_ne_zero : sourceIdentity ≠ 0 := by
  intro h
  let e : A.obj Q := 𝟙 liftedQ
  have hzero : (A.toRightDerivedZero.app Q).hom e = (A.toRightDerivedZero.app Q).hom 0 := by
    rw [map_zero]
    exact h
  have he : e = 0 :=
    (AddCommGrpCat.mono_iff_injective (A.toRightDerivedZero.app Q)).1
      (inferInstance : Mono (A.toRightDerivedZero.app Q)) hzero
  have hid : (𝟙 liftedQ : liftedQ ⟶ liftedQ) = 0 := he
  have hone := ConcreteCategory.congr_hom hid (ULift.up (1 : ZMod 3))
  have hdown : (1 : ZMod 3) = 0 := congrArg ULift.down hone
  exact (by decide : (1 : ZMod 3) ≠ 0) hdown

-- The source class is a genuine boundary before any precomposition comparison is defined.
private def sourceClass : (A.rightDerived 1).obj Z := sourceBoundary.hom sourceIdentity

private theorem sourceClass_ne_zero : sourceClass ≠ 0 := by
  intro h
  apply sourceIdentity_ne_zero
  apply (AddCommGrpCat.mono_iff_injective sourceBoundary).1
    (inferInstance : Mono sourceBoundary)
  simpa only [sourceClass, map_zero] using h

private theorem lifted_identity_three : (3 : ℕ) • (𝟙 liftedQ : liftedQ ⟶ liftedQ) = 0 := by
  ext x
  apply ULift.ext
  change (3 : ℕ) • x.down = 0
  rw [nsmul_eq_mul]
  change (3 : ZMod 3) * (x.down : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 from ZMod.natCast_self 3, zero_mul]

private theorem sourceClass_three : (3 : ℕ) • sourceClass = 0 := by
  let e : A.obj Q := 𝟙 liftedQ
  have he : (3 : ℕ) • e = 0 := lifted_identity_three
  have hidentity : (3 : ℕ) • sourceIdentity = 0 := by
    change (3 : ℕ) • (A.toRightDerivedZero.app Q).hom e = 0
    rw [← map_nsmul (A.toRightDerivedZero.app Q).hom 3 e, he, map_zero]
  change (3 : ℕ) • sourceBoundary.hom sourceIdentity = 0
  rw [← map_nsmul sourceBoundary.hom 3 sourceIdentity, hidentity, map_zero]

private theorem sourceClass_twice_ne_self : (2 : ℕ) • sourceClass ≠ sourceClass := by
  intro h
  apply sourceClass_ne_zero
  have h' : sourceClass + sourceClass = sourceClass + 0 :=
    by simpa only [two_nsmul, add_zero] using h
  exact add_left_cancel h'

private abbrev mappedRow := S.map T
private theorem mapped_shortExact : mappedRow.ShortExact := precompShortExact T S shortExact

private def targetIdentity : (B.rightDerived 0).obj liftedQ :=
  (B.toRightDerivedZero.app liftedQ).hom (show B.obj liftedQ from 𝟙 liftedQ)

private def targetBoundary :
    (B.rightDerived 0).obj liftedQ ⟶ (B.rightDerived 1).obj liftedZ :=
  (B.rightDerivedConnecting 0).app ⟨mappedRow, mapped_shortExact⟩

private def comparisonZero :
    (A.rightDerived 0).obj Q ⟶ (B.rightDerived 0).obj liftedQ :=
  (Functor.rightDerivedPrecompIsoOfIso T B coefficientIso 0).hom.app Q

private def comparisonOne :
    (A.rightDerived 1).obj Z ⟶ (B.rightDerived 1).obj liftedZ :=
  (Functor.rightDerivedPrecompIsoOfIso T B coefficientIso 1).hom.app Z

private instance comparisonOne_isIso : IsIso comparisonOne := by
  change IsIso ((Functor.rightDerivedPrecompIsoOfIso T B coefficientIso 1).hom.app Z)
  infer_instance

private theorem comparison_zero_normalization :
    comparisonZero ≫ B.rightDerivedZeroIsoSelf.hom.app liftedQ =
      A.rightDerivedZeroIsoSelf.hom.app Q := by
  have h := congrArg (fun t => t.app Q)
    (precompDeltaIsoOfIso_zero_normalization T B coefficientIso)
  change comparisonZero ≫ B.rightDerivedZeroIsoSelf.hom.app liftedQ =
    A.rightDerivedZeroIsoSelf.hom.app Q ≫ 𝟙 (A.obj Q) at h
  simpa only [Category.comp_id] using h

private theorem comparison_identity : comparisonZero sourceIdentity = targetIdentity := by
  apply (AddCommGrpCat.mono_iff_injective (B.rightDerivedZeroIsoSelf.hom.app liftedQ)).1
    (inferInstance : Mono (B.rightDerivedZeroIsoSelf.hom.app liftedQ))
  have hc := ConcreteCategory.congr_hom comparison_zero_normalization sourceIdentity
  have ha := ConcreteCategory.congr_hom
    (A.rightDerivedZeroIsoSelf_inv_hom_id_app Q) (show A.obj Q from 𝟙 liftedQ)
  have hb := ConcreteCategory.congr_hom
    (B.rightDerivedZeroIsoSelf_inv_hom_id_app liftedQ) (show B.obj liftedQ from 𝟙 liftedQ)
  exact hc.trans (ha.trans hb.symm)

private theorem comparison_boundary :
    comparisonOne sourceClass = targetBoundary targetIdentity := by
  have h := canonicalConnecting_precompOfIso_value T B coefficientIso 0
    ⟨S, shortExact⟩ sourceIdentity
  change comparisonOne sourceClass = targetBoundary (comparisonZero sourceIdentity) at h
  rw [comparison_identity] at h
  exact h

private theorem target_boundary_ne_zero : targetBoundary targetIdentity ≠ 0 := by
  intro h
  apply sourceClass_ne_zero
  apply (AddCommGrpCat.mono_iff_injective comparisonOne).1
    (inferInstance : Mono comparisonOne)
  simpa only [comparison_boundary, map_zero] using h

private def sourceTwice : A ⟶ A := (2 : ℤ) • 𝟙 A
private def targetTwice : B ⟶ B := (2 : ℤ) • 𝟙 B

private theorem source_twice_zero :
    (NatTrans.rightDerived sourceTwice 0).app Q sourceIdentity =
      (2 : ℕ) • sourceIdentity := by
  let e : A.obj Q := 𝟙 liftedQ
  have h := ConcreteCategory.congr_hom
    (NatTrans.rightDerived_toRightDerivedZero sourceTwice Q) e
  change (NatTrans.rightDerived sourceTwice 0).app Q sourceIdentity =
    (A.toRightDerivedZero.app Q).hom ((sourceTwice.app Q).hom e) at h
  have ht : (sourceTwice.app Q).hom e = (2 : ℕ) • e := by
    change (2 : ℤ) • e = (2 : ℕ) • e
    simp only [two_zsmul, two_nsmul]
  rw [ht] at h
  exact h.trans (map_nsmul (A.toRightDerivedZero.app Q).hom 2 e)

private theorem target_twice_zero :
    (NatTrans.rightDerived targetTwice 0).app liftedQ targetIdentity =
      (2 : ℕ) • targetIdentity := by
  let e : B.obj liftedQ := 𝟙 liftedQ
  have h := ConcreteCategory.congr_hom
    (NatTrans.rightDerived_toRightDerivedZero targetTwice liftedQ) e
  change (NatTrans.rightDerived targetTwice 0).app liftedQ targetIdentity =
    (B.toRightDerivedZero.app liftedQ).hom ((targetTwice.app liftedQ).hom e) at h
  have ht : (targetTwice.app liftedQ).hom e = (2 : ℕ) • e := by
    change (2 : ℤ) • e = (2 : ℕ) • e
    simp only [two_zsmul, two_nsmul]
  rw [ht] at h
  exact h.trans (map_nsmul (B.toRightDerivedZero.app liftedQ).hom 2 e)

private theorem source_twice_positive :
    (NatTrans.rightDerived sourceTwice 1).app Z sourceClass = (2 : ℕ) • sourceClass := by
  have h := ConcreteCategory.congr_hom
    (canonicalConnecting_naturality_functor sourceTwice 0 ⟨S, shortExact⟩) sourceIdentity
  change (NatTrans.rightDerived sourceTwice 1).app Z sourceClass =
    sourceBoundary.hom ((NatTrans.rightDerived sourceTwice 0).app Q sourceIdentity) at h
  rw [source_twice_zero] at h
  exact h.trans (map_nsmul sourceBoundary.hom 2 sourceIdentity)

private theorem two_routes :
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) =
      targetBoundary ((NatTrans.rightDerived targetTwice 0).app liftedQ targetIdentity) := by
  rw [source_twice_positive, map_nsmul comparisonOne.hom 2 sourceClass,
    comparison_boundary, target_twice_zero, map_nsmul targetBoundary.hom 2 targetIdentity]

private theorem target_twice_positive :
    (NatTrans.rightDerived targetTwice 1).app liftedZ (targetBoundary targetIdentity) =
      targetBoundary ((NatTrans.rightDerived targetTwice 0).app liftedQ targetIdentity) := by
  have h := ConcreteCategory.congr_hom
    (canonicalConnecting_naturality_functor targetTwice 0
      ⟨mappedRow, mapped_shortExact⟩) targetIdentity
  exact h

private theorem precomp_coefficient_positive :
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) =
      (NatTrans.rightDerived targetTwice 1).app liftedZ (comparisonOne sourceClass) := by
  rw [comparison_boundary]
  exact two_routes.trans target_twice_positive.symm

private theorem transported_twice_ne_self :
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) ≠
      comparisonOne sourceClass := by
  intro h
  have hi := (AddCommGrpCat.mono_iff_injective comparisonOne).1
    (inferInstance : Mono comparisonOne) h
  rw [source_twice_positive] at hi
  exact sourceClass_twice_ne_self hi

example :
    mappedRow.ShortExact ∧ sourceClass ≠ 0 ∧ (3 : ℕ) • sourceClass = 0 ∧
    targetBoundary targetIdentity ≠ 0 ∧
    comparisonOne sourceClass = targetBoundary targetIdentity ∧
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) =
      targetBoundary ((NatTrans.rightDerived targetTwice 0).app liftedQ targetIdentity) ∧
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) =
      (NatTrans.rightDerived targetTwice 1).app liftedZ (comparisonOne sourceClass) ∧
    comparisonOne ((NatTrans.rightDerived sourceTwice 1).app Z sourceClass) ≠
      comparisonOne sourceClass :=
  ⟨mapped_shortExact, sourceClass_ne_zero, sourceClass_three, target_boundary_ne_zero,
    comparison_boundary, two_routes, precomp_coefficient_positive,
    transported_twice_ne_self⟩

end PrecompositionHomZ3PositiveTests
