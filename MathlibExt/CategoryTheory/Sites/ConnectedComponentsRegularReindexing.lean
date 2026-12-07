/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularIndexedProduct

/-!
# Reindexing relative coordinates of regular sheaf products

A label map `u : K → I` pulls back the indexed product of regular sheaves by its native
projections. On connected components, in relative coordinates, it pulls back the family and
normalizes again at the chosen target index. The source anchor need not be the image of the
target anchor, and `u` need not be injective or surjective.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf.RegularIndexedProduct

universe u

variable (G : Type u) [Group G] {I K : Type u}

local notation "J" => (⊥ : GrothendieckTopology (SingleObj G))

/-- Reindex by taking the universal lift of the projections selected by the label map. -/
def reindex (labels : K → I) : familySheaf G I ⟶ familySheaf G K :=
  Fan.IsLimit.lift (familyIsProduct G) (fun j ↦ projection G (labels j))

/-- The projection at `j` after reindexing is the original projection at `labels j`. -/
@[reassoc]
theorem reindex_projection (labels : K → I) (j : K) :
    reindex G labels ≫ projection G j = projection G (labels j) :=
  Fan.IsLimit.fac (familyIsProduct G) _ j

/-- On sections the native fan lift pulls back a family of group elements. -/
theorem reindex_app (labels : K → I) (X : (SingleObj G)ᵒᵖ) (x : I → G) :
    (reindex G labels).hom.app X x = x ∘ labels := by rfl

/-- Pull back a normalized family and normalize it at the new anchor. -/
def reindexNormalized (labels : K → I) (i₀ : I) (j₀ : K) (r : Normalized G i₀) :
    Normalized G j₀ :=
  normalize G j₀ (r.val ∘ labels)

/-- The new relative coordinate divides on the right by the selected anchor coordinate. -/
theorem reindexNormalized_apply (labels : K → I) (i₀ : I) (j₀ j : K) (r : Normalized G i₀) :
    (reindexNormalized G labels i₀ j₀ r).val j = r.val (labels j) * (r.val (labels j₀))⁻¹ := by
  rfl

/-- The actual map on components induced by the fan lift agrees on every colimit class with
pullback followed by normalization, even when the anchors are not matched by the label map.
Here `colimUnderlyingPresheaf` is the functor underlying `Sheaf.π₀` on the trivial group site. -/
theorem componentsEquiv_reindex (labels : K → I) (i₀ : I) (j₀ : K)
    (c : (colimUnderlyingPresheaf.{0, u, u} J).obj (familySheaf G I)) :
    componentsEquiv G j₀ ((colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels) c) =
      reindexNormalized G labels i₀ j₀ (componentsEquiv G i₀ c) := by
  obtain ⟨X, x, rfl⟩ := Types.jointly_surjective' (F := (familySheaf G I).obj) c
  have hX : X = op (SingleObj.star G) := Subsingleton.elim _ _
  subst X
  let star := op (SingleObj.star G)
  change I → G at x
  have hMap : (colimUnderlyingPresheaf.{0, u, u} J).map (reindex G labels)
      (colimit.ι (familySheaf G I).obj star x) =
        colimit.ι (familySheaf G K).obj star (x ∘ labels) :=
    ConcreteCategory.congr_hom (ι_colimMap (reindex G labels).hom star) x
  refine (congrArg (componentsEquiv G j₀) hMap).trans
    ((componentsEquiv_ι G j₀ (x ∘ labels)).trans ?_)
  refine Eq.trans ?_ (congrArg (reindexNormalized G labels i₀ j₀) (componentsEquiv_ι G i₀ x).symm)
  apply Subtype.ext
  funext j
  change x (labels j) * (x (labels j₀))⁻¹ =
    (x (labels j) * (x i₀)⁻¹) * (x (labels j₀) * (x i₀)⁻¹)⁻¹
  simp [mul_inv_rev, mul_assoc]

end CategoryTheory.Sheaf.RegularIndexedProduct
