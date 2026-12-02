/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHornMapAlgebra

/-!
# Equality transport for enriched Hom maps

For strict simplicially enriched functors, endpoint equality transports commute with changing
source labels, composing target equalities, and restricting along another enriched functor. The
equations identify the resulting simplicial Hom maps at fixed endpoints.
-/

noncomputable section
universe u
open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomRetargetAlgebra
open SimplicialEnrichment HornHomFaces

/-- Source endpoint equalities commute with retargeting the enriched Hom map of F. -/
theorem source_reindex {A B : Carrier.{u}} (F : A ⟶ B) {a b a' b' : A}
    (ha : a = a') (hb : b = b') {x y : B} (hx : F.obj a' = x) (hy : F.obj b' = y) :
    eqToHom (congrArg₂ (fun a b : A => a ⟶[SSet.{u}] b) ha hb) ≫ retargetMap F a' b' hx hy =
      retargetMap F a b ((congrArg F.obj ha).trans hx) ((congrArg F.obj hb).trans hy) := by
  subst a'
  subst b'
  change 𝟙 _ ≫ retargetMap F a b hx hy = retargetMap F a b hx hy
  exact Category.id_comp _

/-- Successive target endpoint transports equal transport along the composite equalities. -/
theorem target_trans {A B : Carrier.{u}} (F : A ⟶ B) (a b : A) {x y x' y' : B}
    (ha : F.obj a = x) (hb : F.obj b = y) (hx : x = x') (hy : y = y') :
    retargetMap F a b ha hb ≫ eqToHom (congrArg₂ (fun x y : B => x ⟶[SSet.{u}] y) hx hy) =
      retargetMap F a b (ha.trans hx) (hb.trans hy) := by
  rw [retargetMap, retargetMap, Category.assoc, eqToHom_trans]

/-- The Hom map of F followed by a retargeted Hom map of G equals the retargeted Hom map of F ≫ G.
-/
theorem restriction_reindex {A B C : Carrier.{u}} (F : A ⟶ B) (G : B ⟶ C) (a b : A)
    {a' b' : B} (ha : F.obj a = a') (hb : F.obj b = b') {x y : C}
    (hx : G.obj a' = x) (hy : G.obj b' = y) :
    F.map a b ≫ eqToHom (congrArg₂ (fun a b : B => a ⟶[SSet.{u}] b) ha hb) ≫
      retargetMap G a' b' hx hy =
    retargetMap (F ≫ G) a b ((congrArg G.obj ha).trans hx) ((congrArg G.obj hb).trans hy) :=
  (congrArg (fun h => F.map a b ≫ h) (source_reindex G ha hb hx hy)).trans
    (HornMapAlgebra.retargetMap_precomp F G a b _ _)

end CategoryTheory.CoherentRealization.HomRetargetAlgebra
