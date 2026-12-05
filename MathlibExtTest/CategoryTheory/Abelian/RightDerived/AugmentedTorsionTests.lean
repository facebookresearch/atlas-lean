/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPrecompositionCoherence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Augmented comparisons on a noninjective torsion module

The coefficient module is the additive group of `ZMod 3`. Its nonzero class `2` is
killed by `3`; multiplication by `2` sends it to `1`. The module is not injective
as an integer module, as witnessed by the monomorphism `3 : ℤ → ℤ`.

An identity coaugmentation of the complex concentrated at degree zero therefore
uses the augmented comparison beyond injective source terms. Its actual homology
class maps to a nonzero derived class, with the stated recovery and torsion laws.
The functorial family consumes object and coefficient naturality for multiplication
by `2` and `3`.

Restriction from `ZMod 3`-modules to integer modules preserves homology and fails
to preserve injectives. The directional derived comparison is nevertheless defined,
and its degree-zero component carries the actual coefficient class `2` to `2`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

attribute [local instance 100] Functor.preservesFiniteLimits_of_preservesHomology
  Functor.preservesFiniteColimits_of_preservesHomology

namespace MathlibExtTest.AugmentedRightDerivedTorsionTests

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev C := ModuleCat.{0} ℤ
private abbrev C₃ := ModuleCat.{0} (ZMod 3)
private abbrev S := ModuleCat.of (ZMod 3) (ZMod 3)
private abbrev U : C₃ ⥤ C := ModuleCat.restrictScalars (Int.castRingHom (ZMod 3))
private abbrev B := U.obj S
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ C := 𝟭 C
private abbrev R : C ⥤ CochainComplex C ℕ := CochainComplex.single₀ C

private instance sourceModuleInjective : Module.Injective (ZMod 3) (ZMod 3) :=
  Module.injective_of_isSemisimpleRing (ZMod 3) (ZMod 3)

private instance sourceObjectInjective : CategoryTheory.Injective S :=
  Module.injective_object_of_injective_module (ZMod 3) (ZMod 3)

private instance : U.Additive := by infer_instance
private instance : PreservesFiniteLimits U := by infer_instance
private instance : PreservesFiniteColimits U := by infer_instance
private instance : U.PreservesHomology := {}

private def triple : Z ⟶ Z := ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private lemma triple_one : triple.hom (1 : ℤ) = (3 : ℤ) := by
  change (3 : ℤ) * 1 = 3
  exact mul_one _

private instance : Mono triple := by
  apply (ModuleCat.mono_iff_injective triple).2
  intro x y h
  have hh : (3 : ℤ) * x = 3 * y := by simpa [triple] using h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hh

private def reduction : Z ⟶ B :=
  ModuleCat.semilinearMapAddEquiv (Int.castRingHom (ZMod 3)) Z S
    { toFun := fun z => (z : ZMod 3)
      map_add' := by intro x y; exact Int.cast_add x y
      map_smul' := by
        intro r z
        change ((r * z : ℤ) : ZMod 3) = (r : ZMod 3) * (z : ZMod 3)
        exact Int.cast_mul r z }

private lemma reduction_one : reduction.hom (1 : ℤ) = (1 : ZMod 3) := by
  change ((1 : ℤ) : ZMod 3) = 1
  exact Int.cast_one

private lemma triple_kills (x : B) : (3 : ℤ) • x = 0 := by
  rw [← Int.cast_smul_eq_zsmul (ZMod 3) (3 : ℤ) x,
    show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_smul]

private theorem target_not_injective : ¬ Injective B := by
  intro hI
  let _ : Injective B := hI
  let b : Z ⟶ B := Injective.factorThru reduction triple
  have hs : triple ≫ b = reduction := Injective.comp_factorThru reduction triple
  have hv : b.hom (triple.hom (1 : ℤ)) = reduction.hom (1 : ℤ) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun f : Z ⟶ B => f.hom (1 : ℤ)) hs
  have hb : b.hom (3 : ℤ) = (1 : ZMod 3) :=
    Eq.trans (α := B) (congrArg (fun z : ℤ => b.hom z) triple_one.symm)
      (Eq.trans (α := B) hv reduction_one)
  have hz : b.hom ((3 : ℤ) • (1 : ℤ)) = 0 :=
    (b.hom.toAddMonoidHom.map_zsmul (3 : ℤ) (1 : ℤ)).trans (triple_kills (b.hom 1))
  have hz' : b.hom (3 : ℤ) = 0 := by
    simpa only [smul_eq_mul, mul_one] using hz
  exact (by decide : (0 : ZMod 3) ≠ 1) (hz'.symm.trans hb)

example : ¬ Injective B := target_not_injective

example : ¬ U.PreservesInjectiveObjects := by
  intro hU
  let _ : U.PreservesInjectiveObjects := hU
  exact target_not_injective (inferInstance : Injective (U.obj S))

example : (2 : ZMod 3) ≠ 0 := by decide

example : (3 : ℤ) • (2 : ZMod 3) = 0 := triple_kills _

private def coaugmentation (X : C) : R.obj X ⟶ R.obj X := 𝟙 _

private instance (X : C) : QuasiIso (coaugmentation X) := by
  dsimp only [coaugmentation]
  infer_instance

private theorem coaugmentation_naturality {X Y : C} (f : X ⟶ Y) :
    coaugmentation X ≫ R.map f = (CochainComplex.single₀ C).map f ≫ coaugmentation Y := by
  simp only [coaugmentation, Category.id_comp, Category.comp_id]

private def familyComparison (n : ℕ) :
    R ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n ⟶ F.rightDerived n :=
  F.augmentedResolutionToRightDerivedNatTrans R coaugmentation
    (fun X => inferInstance) (fun f => coaugmentation_naturality f) n

private abbrev K := R.obj B
private abbrev KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
private abbrev zeroIso := F.rightDerivedZeroIsoSelf

private def comparison : KF.homology 0 ⟶ (F.rightDerived 0).obj B :=
  F.augmentedResolutionToRightDerivedHom K (coaugmentation B) 0

private def classMap : B ⟶ KF.homology 0 :=
  F.mappedCoaugmentationCycle K (coaugmentation B) ≫ KF.homologyπ 0

private def recovery : KF.homology 0 ⟶ B := comparison ≫ zeroIso.hom.app B

private theorem classMap_comparison : classMap ≫ comparison = F.toRightDerivedZero.app B :=
  (Category.assoc _ _ _).trans
    (F.augmentedResolutionToRightDerivedHom_coaugmentation K (coaugmentation B))

private theorem classMap_recovery : classMap ≫ recovery = 𝟙 B :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ zeroIso.hom.app B) classMap_comparison).trans
      (F.rightDerivedZeroIsoSelf_inv_hom_id_app B))

private lemma recovery_class (x : B) : recovery.hom (classMap.hom x) = x := by
  have h := congrArg (fun f : B ⟶ B => f.hom x) classMap_recovery
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_id,
    LinearMap.comp_apply, LinearMap.id_apply] using h

private def classTwo : KF.homology 0 := classMap.hom (2 : ZMod 3)
private def derivedTwo : (F.rightDerived 0).obj B := comparison.hom classTwo

example : recovery.hom classTwo = (2 : ZMod 3) := recovery_class _

example : (zeroIso.hom.app B).hom derivedTwo = (2 : ZMod 3) := recovery_class _

example : classTwo ≠ 0 := by
  intro h
  have hz : recovery.hom classTwo = 0 :=
    (congrArg recovery.hom h).trans recovery.hom.map_zero
  exact (by decide : (2 : ZMod 3) ≠ 0) ((recovery_class (2 : ZMod 3)).symm.trans hz)

example : derivedTwo ≠ 0 := by
  intro h
  have hz : (zeroIso.hom.app B).hom derivedTwo = 0 :=
    (congrArg (zeroIso.hom.app B).hom h).trans (zeroIso.hom.app B).hom.map_zero
  exact (by decide : (2 : ZMod 3) ≠ 0) ((recovery_class (2 : ZMod 3)).symm.trans hz)

example : (3 : ℤ) • classTwo = 0 := by
  calc
    (3 : ℤ) • classTwo = classMap.hom ((3 : ℤ) • (2 : ZMod 3)) :=
      (classMap.hom.toAddMonoidHom.map_zsmul _ _).symm
    _ = classMap.hom 0 := congrArg classMap.hom (triple_kills _)
    _ = 0 := classMap.hom.map_zero

example : (3 : ℤ) • derivedTwo = 0 := by
  calc
    (3 : ℤ) • derivedTwo = (comparison.hom.comp classMap.hom) ((3 : ℤ) • (2 : ZMod 3)) :=
      ((comparison.hom.comp classMap.hom).toAddMonoidHom.map_zsmul _ _).symm
    _ = (comparison.hom.comp classMap.hom) 0 :=
      congrArg (comparison.hom.comp classMap.hom) (triple_kills _)
    _ = 0 := (comparison.hom.comp classMap.hom).map_zero

private def multiply (k : ℤ) : B ⟶ B := k • 𝟙 B

example : (multiply 2).hom (2 : ZMod 3) = (1 : ZMod 3) := by
  change (2 : ℤ) • (2 : ZMod 3) = (1 : ZMod 3)
  decide

example : (multiply 3).hom (2 : ZMod 3) = (0 : ZMod 3) := by
  change (3 : ℤ) • (2 : ZMod 3) = (0 : ZMod 3)
  decide

example : (familyComparison 0).app B = comparison := rfl

example (n : ℕ) :
    (R ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n).map (multiply 2) ≫
      (familyComparison n).app B =
    (familyComparison n).app B ≫ (F.rightDerived n).map (multiply 2) :=
  (familyComparison n).naturality (multiply 2)

example (n : ℕ) :
    (R ⋙ F.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n).map (multiply 3) ≫
      (familyComparison n).app B =
    (familyComparison n).app B ≫ (F.rightDerived n).map (multiply 3) :=
  (familyComparison n).naturality (multiply 3)

private def coefficient (k : ℤ) : F ⟶ F where
  app X := k • 𝟙 X
  naturality {X Y} f := by
    change f ≫ (k • 𝟙 Y) = (k • 𝟙 X) ≫ f
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

example : ((coefficient 2).app B).hom (2 : ZMod 3) = (1 : ZMod 3) := by
  change (2 : ℤ) • (2 : ZMod 3) = (1 : ZMod 3)
  decide

example : ((coefficient 3).app B).hom (2 : ZMod 3) = (0 : ZMod 3) := by
  change (3 : ℤ) • (2 : ZMod 3) = (0 : ZMod 3)
  decide

example (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (coefficient 2) (ComplexShape.up ℕ)).app K) n ≫
      F.augmentedResolutionToRightDerivedHom K (coaugmentation B) n =
    F.augmentedResolutionToRightDerivedHom K (coaugmentation B) n ≫
      (NatTrans.rightDerived (coefficient 2) n).app B :=
  augmentedResolutionToRightDerivedHom_naturality_functor (coefficient 2)
    K (coaugmentation B) n

example (n : ℕ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (coefficient 3) (ComplexShape.up ℕ)).app K) n ≫
      F.augmentedResolutionToRightDerivedHom K (coaugmentation B) n =
    F.augmentedResolutionToRightDerivedHom K (coaugmentation B) n ≫
      (NatTrans.rightDerived (coefficient 3) n).app B :=
  augmentedResolutionToRightDerivedHom_naturality_functor (coefficient 3)
    K (coaugmentation B) n

private def derivedRecovery : (F.rightDerived 0).obj B ⟶ B := zeroIso.hom.app B

private theorem derivedRecovery_naturality (k : ℤ) :
    (F.rightDerived 0).map (multiply k) ≫ derivedRecovery = derivedRecovery ≫ multiply k :=
  zeroIso.hom.naturality (multiply k)

example :
    derivedRecovery.hom (((F.rightDerived 0).map (multiply 2)).hom derivedTwo) =
      (1 : ZMod 3) := by
  have h := congrArg (fun f : (F.rightDerived 0).obj B ⟶ B => f.hom derivedTwo)
    (derivedRecovery_naturality 2)
  change derivedRecovery.hom (((F.rightDerived 0).map (multiply 2)).hom derivedTwo) =
    (multiply 2).hom (derivedRecovery.hom derivedTwo) at h
  rw [show derivedRecovery.hom derivedTwo = (2 : ZMod 3) from recovery_class _] at h
  have hm : (multiply 2).hom (2 : ZMod 3) = (1 : ZMod 3) := by
    change (2 : ℤ) • (2 : ZMod 3) = (1 : ZMod 3)
    decide
  exact h.trans hm

example :
    derivedRecovery.hom (((F.rightDerived 0).map (multiply 3)).hom derivedTwo) =
      (0 : ZMod 3) := by
  have h := congrArg (fun f : (F.rightDerived 0).obj B ⟶ B => f.hom derivedTwo)
    (derivedRecovery_naturality 3)
  change derivedRecovery.hom (((F.rightDerived 0).map (multiply 3)).hom derivedTwo) =
    (multiply 3).hom (derivedRecovery.hom derivedTwo) at h
  rw [show derivedRecovery.hom derivedTwo = (2 : ZMod 3) from recovery_class _] at h
  have hm : (multiply 3).hom (2 : ZMod 3) = (0 : ZMod 3) := by
    change (3 : ℤ) • (2 : ZMod 3) = (0 : ZMod 3)
    decide
  exact h.trans hm

private abbrev I₃ : InjectiveResolution S := InjectiveResolution.self S
private def mappedCoaugmentation := Functor.mapCochainCoaugmentation U I₃.ι

private instance : QuasiIso mappedCoaugmentation :=
  Functor.mapCochainCoaugmentation_quasiIso U I₃.ι

example : mappedCoaugmentation.f 0 = U.map (I₃.ι.f 0) :=
  Functor.mapCochainCoaugmentation_f_zero U I₃.ι

example : QuasiIso mappedCoaugmentation := inferInstance

private def directional : (U ⋙ F).rightDerived 0 ⟶ U ⋙ F.rightDerived 0 :=
  Functor.rightDerivedPrecompHomOfPreservesHomology U F 0

private def directionalPoint : ((U ⋙ F).rightDerived 0).obj S :=
  ((U ⋙ F).toRightDerivedZero.app S).hom (2 : ZMod 3)

private def directionalRecovery : ((U ⋙ F).rightDerived 0).obj S ⟶ B :=
  directional.app S ≫ zeroIso.hom.app B

private theorem directional_recovers (x : S) :
    directionalRecovery.hom (((U ⋙ F).toRightDerivedZero.app S).hom x) = x := by
  have h := congrArg (fun t => t.app S)
    (Functor.rightDerivedPrecompHomOfPreservesHomology_toRightDerivedZero U F)
  change (U ⋙ F).toRightDerivedZero.app S ≫ directional.app S = F.toRightDerivedZero.app B at h
  have hh := (congrArg (fun f => f ≫ zeroIso.hom.app B) h).trans
    (F.rightDerivedZeroIsoSelf_inv_hom_id_app B)
  have hx := congrArg (fun f : B ⟶ B => f.hom x) hh
  change directionalRecovery.hom (((U ⋙ F).toRightDerivedZero.app S).hom x) = x at hx
  exact hx

example : directionalRecovery.hom directionalPoint = (2 : ZMod 3) :=
  directional_recovers _

example : directionalPoint ≠ 0 := by
  intro h
  have hz : directionalRecovery.hom directionalPoint = 0 :=
    (congrArg directionalRecovery.hom h).trans directionalRecovery.hom.map_zero
  exact (by decide : (2 : ZMod 3) ≠ 0) ((directional_recovers (2 : S)).symm.trans hz)

example : (3 : ℤ) • directionalPoint = 0 := by
  calc
    (3 : ℤ) • directionalPoint =
        ((U ⋙ F).toRightDerivedZero.app S).hom ((3 : ℤ) • (2 : ZMod 3)) :=
      (((U ⋙ F).toRightDerivedZero.app S).hom.toAddMonoidHom.map_zsmul
        (3 : ℤ) (2 : ZMod 3)).symm
    _ = ((U ⋙ F).toRightDerivedZero.app S).hom 0 :=
      congrArg ((U ⋙ F).toRightDerivedZero.app S).hom (triple_kills _)
    _ = 0 := ((U ⋙ F).toRightDerivedZero.app S).hom.map_zero

example (n : ℕ) :
    ((U ⋙ F).rightDerived n).map ((2 : ZMod 3) • 𝟙 S) ≫
        (Functor.rightDerivedPrecompHomOfPreservesHomology U F n).app S =
      (Functor.rightDerivedPrecompHomOfPreservesHomology U F n).app S ≫
        (F.rightDerived n).map (U.map ((2 : ZMod 3) • 𝟙 S)) :=
  (Functor.rightDerivedPrecompHomOfPreservesHomology U F n).naturality ((2 : ZMod 3) • 𝟙 S)

private def splitSequence : ShortComplex C₃ :=
  ShortComplex.mk (biprod.inl : S ⟶ S ⊞ S) (biprod.snd : S ⊞ S ⟶ S) (by simp)

private def splitData : splitSequence.Splitting where
  r := biprod.fst
  s := biprod.inr
  f_r := by simp [splitSequence]
  s_g := by simp [splitSequence]
  id := by
    change biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (S ⊞ S)
    exact biprod.total

private theorem splitSequence_exact : splitSequence.ShortExact := splitData.shortExact

example : splitData.r.hom (splitSequence.f.hom (2 : ZMod 3)) = (2 : ZMod 3) := by
  have h := congrArg (fun f : S ⟶ S => f.hom (2 : ZMod 3)) splitData.f_r
  change splitData.r.hom (splitSequence.f.hom (2 : ZMod 3)) = (2 : ZMod 3) at h
  exact h

example : splitSequence.f.hom (2 : ZMod 3) ≠ 0 := by
  intro h
  have hv : splitData.r.hom (splitSequence.f.hom (2 : ZMod 3)) = 0 :=
    (congrArg splitData.r.hom h).trans splitData.r.hom.map_zero
  have hr := congrArg (fun f : S ⟶ S => f.hom (2 : ZMod 3)) splitData.f_r
  change splitData.r.hom (splitSequence.f.hom (2 : ZMod 3)) = (2 : ZMod 3) at hr
  exact (by decide : (2 : ZMod 3) ≠ 0) (hr.symm.trans hv)

example : splitSequence.g.hom (splitSequence.f.hom (2 : ZMod 3)) = 0 := by
  have h := congrArg (fun f : S ⟶ S => f.hom (2 : ZMod 3)) splitSequence.zero
  change splitSequence.g.hom (splitSequence.f.hom (2 : ZMod 3)) = (0 : ZMod 3) at h
  exact h

example : (splitSequence.map U).ShortExact :=
  splitSequence_exact.map_of_exact U

example (n : ℕ) :
    ((U ⋙ F).rightDerivedConnecting n).app ⟨splitSequence, splitSequence_exact⟩ ≫
        (Functor.rightDerivedPrecompHomOfPreservesHomology U F (n + 1)).app splitSequence.X₁ =
      (Functor.rightDerivedPrecompHomOfPreservesHomology U F n).app splitSequence.X₃ ≫
        (F.rightDerivedConnecting n).app
          ⟨splitSequence.map U,
            splitSequence_exact.map_of_exact U⟩ :=
  Functor.rightDerivedPrecompHomOfPreservesHomology_connecting U F n
    splitSequence splitSequence_exact

example :
    Functor.mapCochainCoaugmentation (U ⋙ F) I₃.ι ≫
        (Functor.mapHomologicalComplexCompIso (F := U) (G := F)
          (Iso.refl (U ⋙ F)) (ComplexShape.up ℕ)).inv.app I₃.cocomplex =
      Functor.mapCochainCoaugmentation F (Functor.mapCochainCoaugmentation U I₃.ι) :=
  Functor.mapCochainCoaugmentation_comp U F I₃.ι

example (n : ℕ) :
    CohomologicalDeltaFunctor.Hom.app
        (Functor.rightDerivedPrecompDeltaHomOfPreservesHomology U F) n =
      Functor.rightDerivedPrecompHomOfPreservesHomology U F n :=
  Functor.rightDerivedPrecompDeltaHomOfPreservesHomology_app U F n

end MathlibExtTest.AugmentedRightDerivedTorsionTests
