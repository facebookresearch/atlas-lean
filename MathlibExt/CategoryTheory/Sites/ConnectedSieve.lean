/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.IsConnected

/-!
# Connected covering sieves

The category of a sieve is the full subcategory of the over category on the arrows in the
sieve. Local connectedness of a site requires each covering sieve category to be nonempty and
zigzag-connected. In particular, an empty sieve cannot cover. Every matching family for a
constant presheaf on a connected covering sieve has a unique amalgamation.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace GrothendieckTopology

/-- The full category of arrows of the sieve is nonempty and zigzag-connected. -/
abbrev CoveringSieveConnected {X : C} (S : Sieve X) : Prop :=
  IsConnected S.arrows.category

/-- A site is locally connected if the category of every covering sieve is connected. -/
class IsLocallyConnectedSite (J : GrothendieckTopology C) : Prop where
  /-- Each covering sieve has a connected arrow category. -/
  isConnected_of_mem : ∀ {X}, ∀ S ∈ J X, CoveringSieveConnected S

/-- If the empty sieve covers some object, the site is not locally connected. -/
theorem not_isLocallyConnectedSite_of_bot_mem (J : GrothendieckTopology C) {X : C}
    (h : (⊥ : Sieve X) ∈ J X) : ¬ J.IsLocallyConnectedSite := by
  intro hJ
  have hConnected := hJ.isConnected_of_mem ⊥ h
  obtain ⟨arrow⟩ := hConnected.is_nonempty
  exact arrow.property

end GrothendieckTopology

/-- A constant presheaf of types on a locally connected site is already a sheaf. -/
theorem isSheaf_const_obj (J : GrothendieckTopology C) [J.IsLocallyConnectedSite] (A : Type w) :
    Presheaf.IsSheaf J ((Functor.const Cᵒᵖ).obj A) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  let : IsConnected S.arrows.category :=
    GrothendieckTopology.IsLocallyConnectedSite.isConnected_of_mem S hS
  let value (arrow : S.arrows.category) : A :=
    @x arrow.obj.left arrow.obj.hom arrow.property
  have value_eq (source target : S.arrows.category) (f : source ⟶ target) :
      value source = value target := by
    exact hx (𝟙 source.obj.left) f.hom.left source.property target.property (by simp)
  let anchor : S.arrows.category := Classical.arbitrary _
  refine ⟨value anchor, ?_, ?_⟩
  · intro Y g hg
    change value anchor = value (S.arrows.categoryMk g hg)
    exact constant_of_preserves_morphisms value value_eq _ _
  · intro b hb
    exact @hb anchor.obj.left anchor.obj.hom anchor.property

end CategoryTheory
