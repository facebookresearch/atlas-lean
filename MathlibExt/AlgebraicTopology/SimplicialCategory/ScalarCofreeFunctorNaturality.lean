/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCofreeFunctorUniversal

/-!
# Naturality of cofree enrichment

For a fixed simplex degree `q`, ordinary functors induce enriched functors between cofree
enrichments by acting on each operator-indexed arrow. This preserves identities and composition. The
cofree universal bijection is natural under ordinary target postcomposition and enriched source
precomposition.
-/

noncomputable section
universe u v w z t
open CategoryTheory

namespace SSet.ScalarCofree

variable (q : SimplexCategoryᵒᵖ) {E : Type v} [Category.{u} E] {D : Type w} [Category.{u} D]

/-- For ordinary categories `E,D`, degree `q` and functor `F : E ⥤ D`, the enriched functor
between their cofree enrichments with object map `F.obj` and arrow-family action `h ↦ (θ ↦
F.map (h θ))`. -/
def map (F : E ⥤ D) :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    let _ : EnrichedCategory SSet.{u} D := enrichment q D
    EnrichedFunctor SSet.{u} E D := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  let _ : EnrichedCategory SSet.{u} D := enrichment q D
  exact {
    obj := F.obj
    map _x _y := {
      app _n := ↾fun h θ => F.map (h θ)
      naturality _n _m _f := by
        apply ConcreteCategory.hom_ext
        intro h
        rfl }
    map_id x := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro _h
      funext θ
      exact F.map_id x
    map_comp _x _y _z := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro h
      funext θ
      exact F.map_comp (h.1 θ) (h.2 θ) }

/-- For an ordinary category `E` and degree `q`, the cofree image of `𝟭 E` is the identity
enriched functor. -/
theorem map_id :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    map q (𝟭 E) = EnrichedFunctor.id SSet.{u} E := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  apply EnrichedFunctor.ext SSet.{u} (F := map q (𝟭 E)) (G :=
    EnrichedFunctor.id SSet.{u} E) (fun _ => rfl)
  intro x y
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  rfl

/-- For ordinary functors `F : E ⥤ D`, `G : D ⥤ K` and degree `q`, the cofree image of `F ⋙ G` is
the composite of their cofree enriched images. -/
theorem map_comp {K : Type z} [Category.{u} K] (F : E ⥤ D) (G : D ⥤ K) :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    let _ : EnrichedCategory SSet.{u} D := enrichment q D
    let _ : EnrichedCategory SSet.{u} K := enrichment q K
    map q (F ⋙ G) = (map q F).comp SSet.{u} (map q G) := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  let _ : EnrichedCategory SSet.{u} D := enrichment q D
  let _ : EnrichedCategory SSet.{u} K := enrichment q K
  apply EnrichedFunctor.ext SSet.{u}
    (F := map q (F ⋙ G)) (G := (map q F).comp SSet.{u} (map q G)) (fun _ => rfl)
  intro x y
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  rfl

/-- For a simplicially enriched category `C`, ordinary categories `E,D`, degree `q` and ordinary
functors `F : ScalarObject C q ⥤ E`, `G : E ⥤ D`, the enriched extension of `F` followed by
the cofree image of `G` equals the enriched extension of `F ⋙ G`. -/
theorem ofFunctor_target {C : Type t} [EnrichedCategory SSet.{u} C]
    (F : ScalarObject C q ⥤ E) (G : E ⥤ D) :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    let _ : EnrichedCategory SSet.{u} D := enrichment q D
    (ofFunctor q E F).comp SSet.{u} (map q G) = ofFunctor q D (F ⋙ G) := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  let _ : EnrichedCategory SSet.{u} D := enrichment q D
  apply EnrichedFunctor.ext SSet.{u}
    (F := (ofFunctor q E F).comp SSet.{u} (map q G)) (G := ofFunctor q D (F ⋙ G)) (fun _ => rfl)
  intro x y
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  rfl

/-- For simplicially enriched categories `C,K`, ordinary category `E`, degree `q`, enriched
functor `F : C ⟶ K` and enriched functor `G` from `K` to the cofree enrichment of `E`,
evaluation of `F.comp SSet G` equals `scalarFunctor F q ⋙ toFunctor q E G`. -/
theorem toFunctor_source {C : Type z} [EnrichedCategory SSet.{u} C]
    {K : Type t} [EnrichedCategory SSet.{u} K] (F : EnrichedFunctor SSet.{u} C K) :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    ∀ G : EnrichedFunctor SSet.{u} K E,
      toFunctor q E (F.comp SSet.{u} G) = scalarFunctor F q ⋙ toFunctor q E G := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  dsimp only
  intro G
  rfl

end SSet.ScalarCofree
