/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# Identity restriction of right DG modules

The prescribed enveloping identity fixes its object pairs and enriched Hom maps.
Restriction along it is therefore isomorphic to the original module, with the specified
transport at each module value.
-/

public noncomputable section

namespace MathlibExt.CategoryTheory.DGRestrictionIdentity

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels

universe u

section

variable {k : Type u} [Field k]

private theorem envelopingIdentity (A : DGCat k) (T : EnvelopingMap (𝟙 A)) :
    T.functor = 𝟙 (enveloping A A) := by
  apply EnrichedFunctor.ext (Cochains k) (fun x => T.object_eq x)
  intro x y
  exact (T.map_eq x y).trans (by
    change (𝟙 _) ⊗ₘ (𝟙 _) = 𝟙 _
    simp only [tensorHom_id, id_whiskerRight])

private theorem restrictIdentity (C : DGCat k) (M : RightModule k C) :
    restrictModule (𝟙 C) M = M := by
  cases M with
  | mk F =>
    change DGFunctor.mk ((EnrichedFunctor.id (Cochains k) Cᵒᵖ).comp (Cochains k) F) =
      DGFunctor.mk F
    congr 1

private theorem restrictionObjectIdentity (A : DGCat k) (T : EnvelopingMap (𝟙 A))
    (R : RestrictionModel T.functor) (M : RightModule k (enveloping A A)) :
    R.functor.obj M = M :=
  (R.object_eq M).trans ((congrArg (fun f : enveloping A A ⟶ enveloping A A => restrictModule f M)
    (envelopingIdentity A T)).trans (restrictIdentity (enveloping A A) M))

private theorem moduleComponent_transport {C : DGCat k} {M N : RightModule k C}
    (e : M = N) (x : Cᵒᵖ) : moduleComponent (eqToHom e) x =
      eqToHom (congrArg (fun W : RightModule k C => W.toEnrichedFunctor.obj x) e) := by
  subst N
  change (moduleEvaluationFunctor x).map (𝟙 M) = 𝟙 ((moduleEvaluationFunctor x).obj M)
  exact (moduleEvaluationFunctor x).map_id M

end

/-- Identity restriction is normalized on the actual module values. The isomorphism transports
along the equality obtained from the identity enveloping map and the prescribed restriction. -/
def dg_restriction_identity (k : Type u) [Field k] (A : DGCat k)
    (T : EnvelopingMap (𝟙 A)) (R : RestrictionModel T.functor) :
    RestrictionIdentityModel A T R where
  iso M := eqToIso (restrictionObjectIdentity A T R M)
  value_eq M x y := by
    let z := moduleIndex A A x y
    let e := restrictionObjectIdentity A T R M
    change moduleComponent (eqToHom e) z = (restrictionValueIso T R M x y).hom
    unfold restrictionValueIso
    exact moduleComponent_transport e z

end MathlibExt.CategoryTheory.DGRestrictionIdentity
