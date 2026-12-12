/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

/-!
# Direct images along a refinement of compactifications

For a refinement $r$ of a compactification $c$ of $f$ by another one $d$, this module constructs
`WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.ringedRefinementPasting`: the
isomorphism from the direct image along the open immersion of $d$ followed by the direct image
along $r$ to the direct image along the open immersion of $c$ which, on sections over every object
of the pro-étale site of the ambient scheme of $c$, is restriction along the inverse of the pasting
of base changes `refinementSitePasting` (`RingedRefinementPasting`). It keeps the full name of the
wanted statement it proves.

The comparison is Mathlib's composition of direct images (`SheafOfModules.pushforwardComp`),
followed by the change of site functor along `refinementSitePasting r`
(`SheafOfModules.pushforwardNatIso`). The two ring maps agree by
`coefficientPushforward_refinement`, and the section normalization holds by `rfl`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AdicRingedRefinementPasting

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open ContinuousAdicRingModules AdicRingedSiteOperations AdicDerivedCompactSupports

/-- The inverse of Mathlib's comparison `Over.pullbackComp g₁ g₂` is compatible with the first
projections of the iterated and composite pullbacks. -/
theorem pullbackComp_inv_app_left_fst {X D C : Scheme} (g₁ : X ⟶ D) (g₂ : D ⟶ C) (V : Over C) :
    ((Over.pullbackComp g₁ g₂).inv.app V).left ≫ pullback.fst V.hom (g₁ ≫ g₂) =
      pullback.fst ((Over.pullback g₂).obj V).hom g₁ ≫ pullback.fst V.hom g₂ := by
  have h := congrArg CommaMorphism.left (conjugateEquiv_counit
    ((Over.mapPullbackAdj g₁).comp (Over.mapPullbackAdj g₂)) (Over.mapPullbackAdj (g₁ ≫ g₂))
    (Over.mapComp g₁ g₂).hom V)
  simp only [Over.comp_left, Over.map_map_left, Over.mapPullbackAdj_counit_app, Over.homMk_left,
    Adjunction.comp_counit_app, Over.mapComp_hom_app_left] at h
  rw [Over.pullbackComp, conjugateIsoEquiv_apply_inv, Iso.symm_inv]
  exact h

/-- The composite of the pro-étale base-change comparison `AdicDerivedContracts.baseChangeComp`
with the identification along `g₁ ≫ g₂ = g` is compatible with the first projections of the
pullbacks. -/
theorem baseChangeComp_eqToIso_app_left_fst {X D C : Scheme} (g₁ : X ⟶ D) (g₂ : D ⟶ C)
    (g : X ⟶ C) (h : g₁ ≫ g₂ = g) (U : C.ProEt) :
    ((AdicDerivedContracts.baseChangeComp g₁ g₂ ≪≫
        eqToIso (congrArg (fun k : X ⟶ C ↦ ProEtaleCohomologyFunctoriality.baseChange k) h)).hom.app
          U).left ≫ pullback.fst U.hom g =
      pullback.fst ((ProEtaleCohomologyFunctoriality.baseChange g₂).obj U).hom g₁ ≫
        pullback.fst U.hom g₂ := by
  subst h
  have key : (Scheme.ProEt.forget X).map ((AdicDerivedContracts.baseChangeComp g₁ g₂).hom.app U) =
      (Over.pullbackComp g₁ g₂).inv.app ((Scheme.ProEt.forget C).obj U) := by
    simp only [AdicDerivedContracts.baseChangeComp]
    erw [Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
    rfl
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact (congrArg (· ≫ pullback.fst U.hom (g₁ ≫ g₂)) (congrArg CommaMorphism.left key)).trans
    (pullbackComp_inv_app_left_fst g₁ g₂ ((Scheme.ProEt.forget C).obj U))

section Refinement

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
  {X S : Scheme} {f : X ⟶ S} {c d : Compactification f} (r : Refinement c d)

/-- Base change along `r` followed by base change along the open immersion of `d` is continuous
for the pro-étale topologies. -/
instance baseChangeRefinement_isContinuous :
    (ProEtaleCohomologyFunctoriality.baseChange r.map ⋙
      ProEtaleCohomologyFunctoriality.baseChange d.openMap).IsContinuous
      (Scheme.ProEt.topology c.ambient) (Scheme.ProEt.topology X) :=
  Functor.isContinuous_comp _ _ _ (Scheme.ProEt.topology d.ambient) _

/-- The ring map `E_{c.ambient} ⟶ (r ∘ d.openMap)_* E_X` obtained by composing the ring maps of
the two direct images is the ring map of the direct image along `c.openMap`, transported along
the pasting of base changes `refinementSitePasting r`. -/
theorem coefficientPushforward_refinement :
    coefficientPushforward E r.map ≫
        ((ProEtaleCohomologyFunctoriality.baseChange r.map).sheafPushforwardContinuous RingCat.{1}
          (Scheme.ProEt.topology c.ambient) (Scheme.ProEt.topology d.ambient)).map
          (coefficientPushforward E d.openMap) =
      coefficientPushforward E c.openMap ≫
        (Functor.sheafPushforwardContinuousNatTrans (refinementSitePasting r).hom RingCat.{1}
          (Scheme.ProEt.topology c.ambient) (Scheme.ProEt.topology X)).app
          (coefficientRing E X) := by
  apply ObjectProperty.hom_ext
  ext U a
  let a' : C(U.unop.left, ULift.{1} E) := a
  change (a'.comp (pullback.fst U.unop.hom r.map).base.hom).comp
      (pullback.fst ((ProEtaleCohomologyFunctoriality.baseChange r.map).obj U.unop).hom
        d.openMap).base.hom =
    (a'.comp (pullback.fst U.unop.hom c.openMap).base.hom).comp
      ((refinementSitePasting r).hom.app U.unop).left.base.hom
  apply ContinuousMap.ext
  intro x
  change a' ((pullback.fst ((ProEtaleCohomologyFunctoriality.baseChange r.map).obj U.unop).hom
        d.openMap ≫ pullback.fst U.unop.hom r.map).base.hom x) =
    a' ((((refinementSitePasting r).hom.app U.unop).left ≫
        pullback.fst U.unop.hom c.openMap).base.hom x)
  exact congrArg (fun h : _ ⟶ U.unop.left ↦ a' (h.base.hom x))
    (baseChangeComp_eqToIso_app_left_fst d.openMap r.map c.openMap r.open_square U.unop).symm

end Refinement

/-- Composition of direct images along a refinement, compatible with the pasting of base
changes. -/
@[instance_reducible]
def _root_.WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted.ringedRefinementPasting
    (E : Type) [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] {X S : Scheme} {f : X ⟶ S} {c d : Compactification f}
    (r : Refinement c d) : RingedRefinementPasting E r where
  pushforwardIso :=
    SheafOfModules.pushforwardComp (coefficientPushforward E r.map)
        (coefficientPushforward E d.openMap) ≪≫
      SheafOfModules.pushforwardCongr (coefficientPushforward_refinement E r) ≪≫
      (SheafOfModules.pushforwardNatIso (coefficientPushforward E c.openMap)
        (refinementSitePasting r)).symm
  sections_normalization _ _ _ := rfl

end MathlibExt.AlgebraicGeometry.AdicRingedRefinementPasting
