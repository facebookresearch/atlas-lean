/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Topology.Category.TopCat.PushoutComplement
public import MathlibExt.CategoryTheory.TrivialBundleWithFiberOver
public import MathlibExt.Topology.Category.TopCat.Subspace
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Trivial bundles over complements in a pushout

In `TopCat.{u}`, let `t : X₁ ⟶ X₂`, `l : X₁ ⟶ X₃`, `r : X₂ ⟶ X₄`, and `b : X₃ ⟶ X₄` form a
pushout, with `Set.range r` closed. Let `p : E ⟶ X₄` and `p₃ : E₃ ⟶ X₃` be related by the
pullback square `IsPullback e p₃ p b`. A trivialization of `p₃` with fixed fiber `F` over
`(Set.range l.hom)ᶜ` induces a trivialization of `p` with the same fiber over `(Set.range
r.hom)ᶜ`.

Here `TrivialBundleWithFiberOver F p f` specifies a pullback presentation of `p` along `f`
whose total space is a product of the new base and `F`. Restriction also gives the reverse
construction whenever `b` maps the new-side complement into the ambient complement; this
direction only requires the specified pullback square and the subset condition.
-/

@[expose] public section

universe u

open CategoryTheory Limits Topology

namespace TopCat


variable {X₁ X₂ X₃ X₄ : TopCat.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
variable {E E₃ : TopCat.{u}} {p : E ⟶ X₄} {p₃ : E₃ ⟶ X₃} {e : E₃ ⟶ E}

/-- For a pushout in `TopCat` with closed range of `r`, the restriction of `b` gives an
isomorphism from the original complement of `l` to the complement of `r`. The source
subtype stays the caller's complement; equality with a preimage is used only in the base
homeomorphism. No injectivity of the pushout legs is required. -/
noncomputable def pushoutComplementBaseIso (sqBase : IsPushout t l r b)
    (hr : IsClosed (Set.range r.hom)) :
    TopCat.of ↥((Set.range l.hom)ᶜ) ≅ TopCat.of ↥((Set.range r.hom)ᶜ) := by
  let h_eq : ⇑b ⁻¹' ((Set.range r.hom)ᶜ) = (Set.range l.hom)ᶜ :=
    preimage_compl_range_of_isPushout sqBase
  let h_home : IsHomeomorph (((Set.range r.hom)ᶜ).restrictPreimage b) :=
    isHomeomorph_restrictPreimage_compl_range_of_isPushout sqBase hr
  exact TopCat.isoOfHomeo
    ((Homeomorph.setCongr h_eq.symm).trans (IsHomeomorph.homeomorph _ h_home))

/-- The forward map of the complement isomorphism is the ordinary subspace restriction
of `b` on the caller's original complement. -/
@[simp]
theorem pushoutComplementBaseIso_hom (sqBase : IsPushout t l r b)
    (hr : IsClosed (Set.range r.hom)) :
    (pushoutComplementBaseIso sqBase hr).hom =
      TopCat.subspaceMap b
        (fun _ hz => (preimage_compl_range_of_isPushout sqBase).symm.subset hz) := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  rfl

/-- In `TopCat.{u}`, suppose `t : X₁ ⟶ X₂`, `l : X₁ ⟶ X₃`, `r : X₂ ⟶ X₄`, and `b : X₃ ⟶ X₄` form a
pushout and `Set.range r.hom` is closed. Let `p : E ⟶ X₄`, `p₃ : E₃ ⟶ X₃`, and `e : E₃ ⟶ E`
form the pullback `IsPullback e p₃ p b`. For a fixed fiber `F : TopCat.{u}`, a presentation
`h_new` trivializing `p₃` over `(Set.range l.hom)ᶜ` induces a presentation trivializing `p`
over `(Set.range r.hom)ᶜ`. Both presentations are pullbacks along the corresponding subspace
inclusions with total spaces products of their bases and `F`. -/
noncomputable def trivialBundleWithFiberOverPushoutComplement
    (sqBase : IsPushout t l r b)
    (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b)
    {F : TopCat.{u}}
    (h_new : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (TopCat.subspaceIncl ((Set.range l.hom)ᶜ))) :
    CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p
      (TopCat.subspaceIncl ((Set.range r.hom)ᶜ)) := by
  have h_eq : ⇑b ⁻¹' ((Set.range r.hom)ᶜ) = (Set.range l.hom)ᶜ :=
    preimage_compl_range_of_isPushout sqBase
  let baseIso0 : TopCat.of ↥((Set.range l.hom)ᶜ) ≅ TopCat.of ↥((Set.range r.hom)ᶜ) :=
    pushoutComplementBaseIso sqBase hr
  have h_sub_eq : baseIso0.hom ≫ TopCat.subspaceIncl ((Set.range r.hom)ᶜ) =
      TopCat.subspaceIncl ((Set.range l.hom)ᶜ) ≫ b := by
    rw [pushoutComplementBaseIso_hom]
    exact TopCat.subspaceMap_comp_subspaceIncl b (fun _ hz => h_eq.symm.subset hz)
  let sq_pull : IsPullback (Limits.pullback.fst h_new.p' baseIso0.inv)
      (Limits.pullback.snd h_new.p' baseIso0.inv) h_new.p' baseIso0.inv :=
    IsPullback.of_hasPullback h_new.p' baseIso0.inv
  have h_triv : CategoryTheory.TrivialBundleWithFiber F
      (Limits.pullback.snd h_new.p' baseIso0.inv) :=
    h_new.trivial.pullback sq_pull
  have sq_pasted : IsPullback
      ((Limits.pullback.fst h_new.p' baseIso0.inv ≫ h_new.t) ≫ e)
      (Limits.pullback.snd h_new.p' baseIso0.inv) p
      ((baseIso0.inv ≫ TopCat.subspaceIncl ((Set.range l.hom)ᶜ)) ≫ b) :=
    (sq_pull.paste_horiz h_new.sq).paste_horiz sqQ
  have h_bot : ((baseIso0.inv ≫
      TopCat.subspaceIncl ((Set.range l.hom)ᶜ)) ≫ b) =
      TopCat.subspaceIncl ((Set.range r.hom)ᶜ) := by
    calc ((baseIso0.inv ≫
            TopCat.subspaceIncl ((Set.range l.hom)ᶜ)) ≫ b)
        = baseIso0.inv ≫ (TopCat.subspaceIncl ((Set.range l.hom)ᶜ) ≫ b) := by
          rw [Category.assoc]
      _ = baseIso0.inv ≫ (baseIso0.hom ≫
            TopCat.subspaceIncl ((Set.range r.hom)ᶜ)) := by
          rw [←h_sub_eq]
      _ = (baseIso0.inv ≫ baseIso0.hom) ≫
            TopCat.subspaceIncl ((Set.range r.hom)ᶜ) := by
          rw [←Category.assoc]
      _ = 𝟙 _ ≫ TopCat.subspaceIncl ((Set.range r.hom)ᶜ) := by
          rw [Iso.inv_hom_id]
      _ = TopCat.subspaceIncl ((Set.range r.hom)ᶜ) := by
          rw [Category.id_comp]
  rw [h_bot] at sq_pasted
  exact ⟨Limits.pullback h_new.p' baseIso0.inv,
    Limits.pullback.snd h_new.p' baseIso0.inv,
    (Limits.pullback.fst h_new.p' baseIso0.inv ≫ h_new.t) ≫ e,
    sq_pasted, h_triv⟩

/-- The transported total object is the pullback of the caller's original chart projection
along the inverse complement map. No equality cast changes that input projection. -/
@[simp]
theorem trivialBundleWithFiberOverPushoutComplement_total
    (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b) {F : TopCat.{u}}
    (h_new : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ))) :
    (trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h_new).E' =
      Limits.pullback h_new.p' (pushoutComplementBaseIso sqBase hr).inv := rfl

/-- The transported projection is the native pullback projection over the ambient
complement, with the caller's original chart map retained. -/
@[simp]
theorem trivialBundleWithFiberOverPushoutComplement_projection
    (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b) {F : TopCat.{u}}
    (h_new : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ))) :
    (trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h_new).p' =
      Limits.pullback.snd h_new.p' (pushoutComplementBaseIso sqBase hr).inv := rfl

/-- The transported map to the ambient total space is the first pullback projection,
then the original chart map and the given ambient pullback map. -/
@[simp]
theorem trivialBundleWithFiberOverPushoutComplement_map
    (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b) {F : TopCat.{u}}
    (h_new : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ))) :
    (trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h_new).t =
      (Limits.pullback.fst h_new.p' (pushoutComplementBaseIso sqBase hr).inv ≫ h_new.t) ≫ e := rfl

/-- The fiber coordinate of the transported chart is the first pullback projection
followed by the caller's original fiber coordinate. -/
@[simp]
theorem trivialBundleWithFiberOverPushoutComplement_fiber
    (sqBase : IsPushout t l r b) (hr : IsClosed (Set.range r.hom))
    (sqQ : IsPullback e p₃ p b) {F : TopCat.{u}}
    (h_new : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (subspaceIncl ((Set.range l.hom)ᶜ))) :
    (trivialBundleWithFiberOverPushoutComplement sqBase hr sqQ h_new).trivial.r =
      Limits.pullback.fst h_new.p' (pushoutComplementBaseIso sqBase hr).inv ≫ h_new.trivial.r := rfl

/-- Let `p : E ⟶ X₄`, `p₃ : E₃ ⟶ X₃`, `b : X₃ ⟶ X₄`, and `e : E₃ ⟶ E` form a pullback square in
`TopCat.{u}`. Let `l : X₁ ⟶ X₃`, `r : X₂ ⟶ X₄`, and `F : TopCat.{u}`. If `p` has a trivial
pullback presentation with fiber `F` over `(Set.range r.hom)ᶜ`, and `b` maps `(Set.range
l.hom)ᶜ` into that complement, then restriction yields a trivial pullback presentation of `p₃`
with fiber `F` over `(Set.range l.hom)ᶜ`. -/
noncomputable def trivialBundleWithFiberOverComplementOfAmbient
    (sqQ : IsPullback e p₃ p b)
    {F : TopCat.{u}}
    (hAmb : CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p
      (TopCat.subspaceIncl ((Set.range r.hom)ᶜ)))
    (hMaps : Set.MapsTo b ((Set.range l.hom)ᶜ) ((Set.range r.hom)ᶜ)) :
    CategoryTheory.MorphismProperty.TrivialBundleWithFiberOver F p₃
      (TopCat.subspaceIncl ((Set.range l.hom)ᶜ)) := by
  let g : TopCat.of ↥((Set.range l.hom)ᶜ) ⟶
      TopCat.of ↥((Set.range r.hom)ᶜ) :=
    TopCat.subspaceMap b hMaps
  have hBase : TopCat.subspaceIncl ((Set.range l.hom)ᶜ) ≫ b =
      g ≫ TopCat.subspaceIncl ((Set.range r.hom)ᶜ) :=
    (TopCat.subspaceMap_comp_subspaceIncl b hMaps).symm
  exact hAmb.forwardOfAmbientPullback sqQ hBase
    (IsPullback.of_hasPullback hAmb.p' g)


end TopCat
