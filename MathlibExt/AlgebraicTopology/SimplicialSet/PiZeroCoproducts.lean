/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Connected components of simplicial sets and colimits

The connected-components functor `π₀Functor : SSet ⥤ Type` is the coequalizer of the two
evaluations at `⦋1⦌` and `⦋0⦌` along the face maps (`isColimitCoforkπ₀Functor`). Each evaluation
preserves every colimit that exists in `Type`, and functors preserving colimits of a given shape
are closed under colimits, so `π₀Functor` preserves every colimit of a shape that `Type`
has; no connectedness of the summands is required.

For a binary coproduct `A ⨿ B`, the maps on connected components induced by the two summand
inclusions `coprod.inl` and `coprod.inr` therefore form a coproduct in `Type`: both are injective
and their ranges are complementary.

## Note on sources

The closure statement `preservesColimitsOfShape_isClosedUnderColimitsOfShape` and its proof are
the private instance `preservesColimitsProperty_closedUnderColimits` of
`MathlibExt/AlgebraicTopology/SimplicialSet/ModelCategory/KanComplexWColimits.lean`
(commit `61d1651a348b1cbb5a01b082c72dffae726b2a89`), made public here. The proof of
`π₀Functor_preservesColimitsOfShape` is the argument of the private filtered-shape instance
`π₀Functor_preservesFiltered` of the same file, stated for every shape that `Type` has.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Simplicial

namespace SSet

/-- Functors preserving colimits of shape `K` are closed under colimits of shape `K'`. -/
instance preservesColimitsOfShape_isClosedUnderColimitsOfShape
    {K K' D C : Type*} [Category* K] [Category* K'] [Category* D] [Category* C]
    [HasColimitsOfShape K' C] :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (ObjectProperty.preservesColimitsOfShape K : ObjectProperty (D ⥤ C)) K' where
  colimitsOfShape_le := by
    rintro G ⟨h⟩
    have := h.prop_diag_obj
    have : PreservesColimitsOfShape K h.diag.flip :=
      ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨evaluationJointlyReflectsColimits _
        (fun k' ↦ isColimitOfPreserves (h.diag.obj k') hc)⟩⟩⟩
    let e : h.diag.flip ⋙ colim ≅ G :=
      NatIso.ofComponents (fun d ↦
        (colimit.isColimit (h.diag.flip.obj d)).coconePointUniqueUpToIso
          (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj d) h.isColimit))
    exact preservesColimitsOfShape_of_natIso e

/-- The connected-components functor preserves every colimit of a shape that `Type` has. -/
instance π₀Functor_preservesColimitsOfShape (K : Type*) [Category* K]
    [HasColimitsOfShape K (Type u)] :
    PreservesColimitsOfShape K π₀Functor.{u} := by
  change (ObjectProperty.preservesColimitsOfShape K :
    ObjectProperty (SSet.{u} ⥤ Type u)) coforkπ₀Functor.{u}.pt
  apply (ObjectProperty.preservesColimitsOfShape K).prop_of_isColimit
    isColimitCoforkπ₀Functor.{u}
  rintro (_ | _) <;> dsimp <;> infer_instance

variable (A B : SSet.{u})

/-- The maps on connected components induced by the two summand inclusions of a binary
coproduct form a coproduct cofan in `Type`. -/
noncomputable def π₀CoprodIsColimit :
    IsColimit (BinaryCofan.mk (π₀Functor.map (coprod.inl : A ⟶ A ⨿ B))
      (π₀Functor.map (coprod.inr : B ⟶ A ⨿ B))) :=
  (isColimitMapCoconeBinaryCofanEquiv π₀Functor.{u} coprod.inl coprod.inr)
    (isColimitOfPreserves π₀Functor.{u} (coprodIsCoprod A B))

/-- The first summand inclusion is injective on connected components. -/
theorem mapπ₀_coprod_inl_injective :
    Function.Injective (mapπ₀ (coprod.inl : A ⟶ A ⨿ B)) :=
  ((Types.binaryCofan_isColimit_iff _).1 ⟨π₀CoprodIsColimit A B⟩).1

/-- The second summand inclusion is injective on connected components. -/
theorem mapπ₀_coprod_inr_injective :
    Function.Injective (mapπ₀ (coprod.inr : B ⟶ A ⨿ B)) :=
  ((Types.binaryCofan_isColimit_iff _).1 ⟨π₀CoprodIsColimit A B⟩).2.1

/-- The connected components of `A ⨿ B` split into those of `A` and those of `B`. -/
theorem isCompl_range_mapπ₀_coprod :
    IsCompl (Set.range (mapπ₀ (coprod.inl : A ⟶ A ⨿ B)))
      (Set.range (mapπ₀ (coprod.inr : B ⟶ A ⨿ B))) :=
  ((Types.binaryCofan_isColimit_iff _).1 ⟨π₀CoprodIsColimit A B⟩).2.2

end SSet
