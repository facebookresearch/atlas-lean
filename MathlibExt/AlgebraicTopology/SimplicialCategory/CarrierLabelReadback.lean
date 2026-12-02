/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CarrierLabelMaps

/-!
# Reindexing a target at prescribed vertex images

Let `C : FixedObjects O`, `D` be a simplicial category, `b : O → D`, and `F : C.val ⟶ D`. If `F.obj
(vertex C x) = b x` for every `x : O`, transport the Hom maps along these endpoint equalities to
obtain a fixed-label map to `D` reindexed along `b`. Projection recovers `F` and determines this map
uniquely.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.CarrierLabelReadback
open FixedObjects

variable {O : Type u} (C : FixedObjects O) {D : Carrier.{u}}
variable (b : O → D) (F : C.val ⟶ D) (h : ∀ x, F.obj (vertex C x) = b x)

/--
Assuming `F.obj (vertex C x) = b x` for all labels `x`, transport the Hom map of `F` along its two
endpoint equalities.
-/
def originalHom (x y : O) : hom C x y ⟶ hom (CarrierReindexing.object D b) x y :=
  F.map (vertex C x) (vertex C y) ≫ eqToHom (by rw [h x, h y]; rfl)

private theorem originalHom_identity (x : O) :
    identityMap C x ≫ originalHom C b F h x x =
      identityMap (CarrierReindexing.object D b) x := by
  change eId SSet.{u} (vertex C x) ≫
    (F.map (vertex C x) (vertex C x) ≫ eqToHom _) = eId SSet.{u} (b x)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ eqToHom (by rw [h x])) (F.map_id (vertex C x))).trans
      (EnrichedHomEqualityTransport.identity (h x)))

private theorem originalHom_composition (x y z : O) :
    compositionMap C x y z ≫ originalHom C b F h x z =
      (originalHom C b F h x y ⊗ₘ originalHom C b F h y z) ≫
        compositionMap (CarrierReindexing.object D b) x y z := by
  have hf := congrArg (fun k => k ≫ eqToHom (by rw [h x, h z]))
    (F.map_comp (vertex C x) (vertex C y) (vertex C z))
  have ht := EnrichedHomEqualityTransport.composition (V := SSet.{u}) (C := D)
    (h x) (h y) (h z)
  have hh := congrArg (fun k =>
    (F.map (vertex C x) (vertex C y) ⊗ₘ F.map (vertex C y) (vertex C z)) ≫ k) ht
  change eComp SSet.{u} (vertex C x) (vertex C y) (vertex C z) ≫
      (F.map (vertex C x) (vertex C z) ≫ eqToHom _) =
    ((F.map (vertex C x) (vertex C y) ≫ eqToHom _) ⊗ₘ
      (F.map (vertex C y) (vertex C z) ≫ eqToHom _)) ≫ eComp SSet.{u} (b x) (b y) (b z)
  simpa only [EnrichedHomEqualityTransport.hom, Category.assoc,
    ← tensorHom_comp_tensorHom] using
    (Category.assoc _ _ _).symm.trans (hf.trans ((Category.assoc _ _ _).trans hh))

/--
Assuming `F.obj (vertex C x) = b x` for all labels `x`, construct the fixed-label map from `C` to
`D` reindexed along `b`.
-/
def map : C ⟶ CarrierReindexing.object D b :=
  ofHomMaps (originalHom C b F h) (originalHom_identity C b F h) (originalHom_composition C b F h)

/--
Under the vertex-image hypothesis, the fixed-label map sends each object `x : C.val` to its label
`label C x` in the reindexed target.
-/
theorem map_obj (x : C.val) : (map C b F h).val.obj x = label C x := rfl

/--
Under the vertex-image hypothesis, the Hom map of the fixed-label map is `originalHom C b F h x y`
for each pair of labels.
-/
theorem homMap_map (x y : O) : homMap (map C b F h) x y = originalHom C b F h x y :=
  homMap_ofHomMaps _ _ _ x y

/--
Under the vertex-image hypothesis, projecting the fixed-label map along `b` gives `F`.
-/
theorem map_fac : (map C b F h).val ≫ CarrierReindexing.toTarget D b = F := by
  refine EnrichedFunctor.ext SSet.{u}
    (F := (map C b F h).val ≫ CarrierReindexing.toTarget D b) (G := F) (fun x => ?_) ?_
  · change b (label C x) = F.obj x
    have hx := h (label C x)
    rw [vertex_label] at hx
    exact hx.symm
  · intro x y
    obtain ⟨s, hs⟩ := (FixedObjects.verticesEquiv C).surjective x
    obtain ⟨t, ht⟩ := (FixedObjects.verticesEquiv C).surjective y
    change vertex C s = x at hs
    change vertex C t = y at ht
    subst x
    subst y
    let G := map C b F h
    have hsG : G.val.obj (vertex C s) = s := map_vertex G s
    have htG : G.val.obj (vertex C t) = t := map_vertex G t
    let hb : hom (CarrierReindexing.object D b) s t =
        (F.obj (vertex C s) ⟶[SSet.{u}] F.obj (vertex C t)) :=
      congrArg₂ (fun x y : D => (x ⟶[SSet.{u}] y)) (h s).symm (h t).symm
    have hm : originalHom C b F h s t ≫ eqToHom hb =
        F.map (vertex C s) (vertex C t) := by
      unfold originalHom
      erw [Category.assoc, eqToHom_trans]
      simp only [eqToHom_refl, Category.comp_id]
    have he := (congrArg
      (fun k : hom C s t ⟶ hom (CarrierReindexing.object D b) s t => k ≫ eqToHom hb)
      (homMap_map C b F h s t)).trans hm
    unfold FixedObjects.homMap at he
    erw [Category.assoc, eqToHom_trans] at he
    let hp : (G.val.obj (vertex C s) ⟶[SSet.{u}] G.val.obj (vertex C t)) =
        (F.obj (vertex C s) ⟶[SSet.{u}] F.obj (vertex C t)) :=
      congrArg₂ (fun x y : D => (x ⟶[SSet.{u}] y))
        ((congrArg b hsG).trans (h s).symm) ((congrArg b htG).trans (h t).symm)
    change (G.val.map (vertex C s) (vertex C t) ≫ 𝟙 _) ≫ eqToHom hp =
      F.map (vertex C s) (vertex C t)
    simpa only [Category.comp_id] using he

/--
Under the vertex-image hypothesis, any fixed-label map `G` whose projection is `F` equals `map C b F
h`.
-/
theorem map_unique (G : C ⟶ CarrierReindexing.object D b)
    (hG : G.val ≫ CarrierReindexing.toTarget D b = F) : G = map C b F h :=
  CarrierLabelMaps.projection_injective b (hG.trans (map_fac C b F h).symm)

end CategoryTheory.SimplicialEnrichment.CarrierLabelReadback
