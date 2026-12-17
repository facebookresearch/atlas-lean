/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceComparisonMap

/-!
# Acyclicity criterion for the exact-source comparison isomorphism

At an injective source object, the positive-degree comparison is invertible
exactly when the corresponding derived target object vanishes. If the original
coefficient map is an isomorphism, the comparisons are invertible at all objects
and degrees exactly when the exact source functor sends injectives to
coefficient-acyclic objects. Preservation of injective objects is a sufficient
condition, and retains its original role in the existing precomposition Iso.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The comparison at an injective source object detects actual target acyclicity. -/
theorem rightDerivedExactSourceMap_isIso_iff_at_injective
    (α : P ⟶ S ⋙ F) (n : ℕ) (I : A) [Injective I] :
    IsIso ((rightDerivedExactSourceMap S P F α (n + 1)).app I) ↔
      IsZero ((F.rightDerived (n + 1)).obj (S.obj I)) := by
  have hs : IsZero ((P.rightDerived (n + 1)).obj I) :=
    P.isZero_rightDerived_obj_injective_succ n I
  constructor
  · intro h
    letI := h
    exact (asIso ((rightDerivedExactSourceMap S P F α (n + 1)).app I)).isZero_iff.mp hs
  · intro ht
    exact hs.isIso ht _

/-- Coefficient acyclicity on source injectives makes the precomposed delta-functor universal. -/
theorem precomp_isUniversal_of_injective_acyclicity
    (hA : ∀ (I : A), Injective I → ∀ n : ℕ,
      IsZero ((F.rightDerived (n + 1)).obj (S.obj I))) :
    CohomologicalDeltaFunctor.IsUniversal A D
      (CohomologicalDeltaFunctor.precompose S (precompShortExact S)
        F.rightDerivedDeltaFunctor) := by
  apply CohomologicalDeltaFunctor.isUniversal_of_effaceable
  intro n
  change (S ⋙ F.rightDerived (n + 1)).IsEffaceable
  intro X
  let I : A := (injectiveResolution X).cocomplex.X 0
  let ι : X ⟶ I := (injectiveResolution X).ι.f 0
  have hI : Injective I := by
    dsimp [I]
    infer_instance
  have hι : Mono ι := by
    dsimp [ι]
    exact mono_of_isLimit_fork (injectiveResolution X).isLimitKernelFork
  exact ⟨I, ι, hι, (hA I hI n).eq_of_tgt _ _⟩

/-- The normalized comparison is invertible when the exact source sends injectives to acyclics. -/
theorem exactSourceDeltaMap_isIso_of_injective_acyclicity
    (e : P ≅ S ⋙ F)
    (hA : ∀ (I : A), Injective I → ∀ n : ℕ,
      IsZero ((F.rightDerived (n + 1)).obj (S.obj I))) :
    IsIso (exactSourceDeltaMap S P F e.hom) := by
  let T := CohomologicalDeltaFunctor.precompose S (precompShortExact S)
    F.rightDerivedDeltaFunctor
  have hT : CohomologicalDeltaFunctor.IsUniversal A D T :=
    precomp_isUniversal_of_injective_acyclicity S F hA
  let e₀ : P.rightDerivedDeltaFunctor.T 0 ≅ T.T 0 :=
    P.rightDerivedZeroIsoSelf ≪≫ e ≪≫ (precompTargetZeroIso S F).symm
  let E := CohomologicalDeltaFunctor.isoOfZeroIso A D P.rightDerivedDeltaFunctor T
    P.isUniversal_rightDerivedDeltaFunctor hT e₀
  have hE : E.hom = exactSourceDeltaMap S P F e.hom := by
    apply exactSourceDeltaMap_unique S P F e.hom
    have h₀ := CohomologicalDeltaFunctor.isoOfZeroIso_hom_app_zero A D
      P.rightDerivedDeltaFunctor T P.isUniversal_rightDerivedDeltaFunctor hT e₀
    rw [h₀]
    apply NatTrans.ext
    funext X
    change (P.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X ≫
        (precompTargetZeroIso S F).inv.app X) ≫ (precompTargetZeroIso S F).hom.app X =
      P.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← hE]
  infer_instance

/-- Every ordinary degree comparison is invertible under the same actual acyclicity condition. -/
theorem rightDerivedExactSourceMap_isIso_of_injective_acyclicity
    (e : P ≅ S ⋙ F)
    (hA : ∀ (I : A), Injective I → ∀ n : ℕ,
      IsZero ((F.rightDerived (n + 1)).obj (S.obj I))) (n : ℕ) :
    IsIso (rightDerivedExactSourceMap S P F e.hom n) := by
  letI := exactSourceDeltaMap_isIso_of_injective_acyclicity S P F e hA
  change IsIso ((CohomologicalDeltaFunctor.evaluation A D n).map
    (exactSourceDeltaMap S P F e.hom))
  infer_instance

/-- The exact-source comparisons detect precisely coefficient acyclicity on injectives. -/
theorem rightDerivedExactSourceMap_all_isIso_iff_injective_acyclicity (e : P ≅ S ⋙ F) :
    (∀ n : ℕ, IsIso (rightDerivedExactSourceMap S P F e.hom n)) ↔
      ∀ (I : A), Injective I → ∀ n : ℕ,
        IsZero ((F.rightDerived (n + 1)).obj (S.obj I)) := by
  constructor
  · intro h I hI n
    letI := hI
    letI := h (n + 1)
    apply (rightDerivedExactSourceMap_isIso_iff_at_injective S P F e.hom n I).mp
    infer_instance
  · intro h n
    exact rightDerivedExactSourceMap_isIso_of_injective_acyclicity S P F e h n

/-- The existing injective-preservation hypothesis implies the acyclicity actually needed. -/
theorem rightDerivedExactSourceMap_isIso_of_preservesInjectives
    [S.PreservesInjectiveObjects] (e : P ≅ S ⋙ F) (n : ℕ) :
    IsIso (rightDerivedExactSourceMap S P F e.hom n) := by
  apply rightDerivedExactSourceMap_isIso_of_injective_acyclicity S P F e
  intro I hI q
  letI : Injective (S.obj I) := Functor.PreservesInjectiveObjects.injective_obj hI
  exact F.isZero_rightDerived_obj_injective_succ q (S.obj I)

end CategoryTheory.Functor.RightDerived
