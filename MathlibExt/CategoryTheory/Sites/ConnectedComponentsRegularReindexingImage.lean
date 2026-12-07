/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularReindexing

/-!
# Injectivity and surjectivity on components of reindexed regular sheaf products

For an inhabited target index type, choose a target anchor `j₀` and its image as the
source anchor. In these coordinates the component map is ordinary restriction of
normalized families. Restoring the common anchor value reduces both tests to the
corresponding tests for restriction of arbitrary families. Surjectivity also has an
empty-target case, where every target section is the empty family.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularIndexedProduct

universe u

variable (G : Type u) [Group G] {I K : Type u} (labels : K → I)

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))

private theorem aligned_apply (j₀ j : K) (r : Normalized G (labels j₀)) :
    (reindexNormalized G labels (labels j₀) j₀ r).val j = r.val (labels j) := by
  rw [reindexNormalized_apply, r.property, inv_one, mul_one]

private theorem injective_normalized_iff [Nontrivial G] (j₀ : K) :
    Function.Injective (reindexNormalized G labels (labels j₀) j₀) ↔
      Function.Surjective labels := by
  constructor
  · intro h
    apply (Function.injective_comp_right_iff_surjective (γ := G)).mp
    intro x y hxy
    have ha : x (labels j₀) = y (labels j₀) := congrFun hxy j₀
    have hn : reindexNormalized G labels (labels j₀) j₀ (normalize G (labels j₀) x) =
        reindexNormalized G labels (labels j₀) j₀ (normalize G (labels j₀) y) := by
      apply Subtype.ext
      funext j
      simp only [aligned_apply]
      change x (labels j) * (x (labels j₀))⁻¹ = y (labels j) * (y (labels j₀))⁻¹
      have hj : x (labels j) = y (labels j) := congrFun hxy j
      rw [hj, ha]
    funext i
    have hi := congrArg (fun r : Normalized G (labels j₀) ↦ r.val i) (h hn)
    change x i * (x (labels j₀))⁻¹ = y i * (y (labels j₀))⁻¹ at hi
    rw [ha] at hi
    exact mul_right_cancel hi
  · intro hs x y hxy
    apply Subtype.ext
    funext i
    obtain ⟨j, rfl⟩ := hs i
    have hj := congrArg (fun r : Normalized G j₀ ↦ r.val j) hxy
    simpa only [aligned_apply] using hj

private theorem surjective_normalized_iff [Nontrivial G] (j₀ : K) :
    Function.Surjective (reindexNormalized G labels (labels j₀) j₀) ↔
      Function.Injective labels := by
  constructor
  · intro h
    apply (Function.surjective_comp_right_iff_injective (γ := G)).mp
    intro y
    obtain ⟨r, hr⟩ := h (normalize G j₀ y)
    refine ⟨fun i ↦ r.val i * y j₀, ?_⟩
    funext j
    have hj := congrArg (fun s : Normalized G j₀ ↦ s.val j) hr
    rw [aligned_apply] at hj
    change r.val (labels j) = y j * (y j₀)⁻¹ at hj
    change r.val (labels j) * y j₀ = y j
    rw [hj, mul_assoc, inv_mul_cancel, mul_one]
  · intro hi r
    obtain ⟨x, hx⟩ := hi.surjective_comp_right' (fun _ ↦ (1 : G)) r.val
    have ha : x (labels j₀) = r.val j₀ := congrFun hx j₀
    refine ⟨⟨x, ha.trans r.property⟩, ?_⟩
    apply Subtype.ext
    funext j
    rw [aligned_apply]
    exact congrFun hx j

/-- Reindexing on actual connected components is injective exactly when every source label
is hit, provided there is a target anchor and the group is nontrivial. -/
theorem injective_components_reindex_iff [Nontrivial G] [Nonempty K] :
    Function.Injective ((colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels)) ↔
      Function.Surjective labels := by
  obtain ⟨j₀⟩ := ‹Nonempty K›
  let f := (colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels)
  let e := componentsEquiv G (labels j₀)
  let d := componentsEquiv G j₀
  let r := reindexNormalized G labels (labels j₀) j₀
  have h : d ∘ f = r ∘ e := funext (componentsEquiv_reindex G labels (labels j₀) j₀)
  exact ((d.comp_injective f).symm.trans (h ▸ e.injective_comp r)).trans
    (injective_normalized_iff G labels j₀)

/-- Reindexing on actual connected components is surjective exactly when no two target
indices share a source label. For an empty target index type the empty family is in the image. -/
theorem surjective_components_reindex_iff [Nontrivial G] :
    Function.Surjective ((colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels)) ↔
      Function.Injective labels := by
  let f := (colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels)
  rcases isEmpty_or_nonempty K with hK | hK
  · constructor
    · intro _ j
      exact isEmptyElim j
    · intro _ c
      obtain ⟨X, y, rfl⟩ := Types.jointly_surjective' (F := (familySheaf G K).obj) c
      let x : I → G := fun _ ↦ 1
      refine ⟨colimit.ι (familySheaf G I).obj X x, ?_⟩
      have h : f (colimit.ι (familySheaf G I).obj X x) =
          colimit.ι (familySheaf G K).obj X ((reindex G labels).hom.app X x) :=
        ConcreteCategory.congr_hom (ι_colimMap (reindex G labels).hom X) x
      exact h.trans (congrArg (fun z : K → G ↦ colimit.ι (familySheaf G K).obj X z)
        (Subsingleton.elim _ _))
  · obtain ⟨j₀⟩ := hK
    let e := componentsEquiv G (labels j₀)
    let d := componentsEquiv G j₀
    let r := reindexNormalized G labels (labels j₀) j₀
    have h : d ∘ f = r ∘ e := funext (componentsEquiv_reindex G labels (labels j₀) j₀)
    exact ((d.comp_surjective f).symm.trans (h ▸ e.surjective_comp r)).trans
      (surjective_normalized_iff G labels j₀)

end CategoryTheory.Sheaf.RegularIndexedProduct
