/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.ConnectedComponents
public import MathlibExt.CategoryTheory.Sites.PointwiseSheafCoproducts

/-!
# Components of pointwise coproducts of sheaves

The connected-components adjunction preserves the pointwise coproduct. Under the resulting
comparison, the class of a tagged section corresponds to its tag and its class in that summand.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}
  [J.IsLocallyConnectedSite]

/-- The map of literal pointwise coproducts induced by a family of summand maps. -/
def pointwiseSumMap {F G : I → Sheaf J (Type w)} (f : ∀ i, F i ⟶ G i) :
    pointwiseSum F ⟶ pointwiseSum G :=
  (pointwiseSumCofanIsColimit F).desc (Cofan.mk (pointwiseSum G)
    (fun i ↦ f i ≫ pointwiseSumι G i))

/-- On sections, the induced map preserves the tag and applies the specified summand map. -/
theorem pointwiseSumMap_app {F G : I → Sheaf J (Type w)} (f : ∀ i, F i ⟶ G i)
    (U : Cᵒᵖ) (i : I) (s : (F i).obj.obj U) :
    (pointwiseSumMap f).hom.app U ⟨i, s⟩ = ⟨i, (f i).hom.app U s⟩ :=
  pointwiseSumCofan_desc_apply F (fun j ↦ f j ≫ pointwiseSumι G j) U i s

variable [HasColimitsOfShape Cᵒᵖ (Type w)]

/-- The image of the literal pointwise coproduct cofan under connected components. -/
def pointwiseSumComponentsCofan (F : I → Sheaf J (Type w)) :
    Cofan (fun i ↦ (π₀ J).obj (F i)) :=
  (Cocone.precompose (Discrete.compNatIsoDiscrete F (π₀ J)).inv).obj
    ((π₀ J).mapCocone (pointwiseSumCofan F))

/-- The image cofan is colimiting by the connected-components adjunction. -/
def pointwiseSumComponentsCofanIsColimit (F : I → Sheaf J (Type w)) :
    IsColimit (pointwiseSumComponentsCofan F) := by
  letI : (π₀.{u, v, w} J).IsLeftAdjoint := (π₀Adj J).isLeftAdjoint
  exact (IsColimit.precomposeHomEquiv (Discrete.compNatIsoDiscrete F (π₀ J)).symm _).2
    (isColimitOfPreserves (π₀ J) (pointwiseSumCofanIsColimit F))

/-- The components of the literal pointwise coproduct are the tagged sum of the components
of the summands. -/
def pointwiseSumComponentsEquiv (F : I → Sheaf J (Type w)) :
    (π₀ J).obj (pointwiseSum F) ≃ Σ i, (π₀ J).obj (F i) :=
  (CofanTypes.equivOfIsColimit ((Cofan.isColimit_cofanTypes_iff
    (pointwiseSumComponentsCofan F)).2 ⟨pointwiseSumComponentsCofanIsColimit F⟩)).symm

/-- In the inverse comparison, use the component map of the actual summand inclusion. -/
theorem pointwiseSumComponentsEquiv_symm_apply (F : I → Sheaf J (Type w))
    (i : I) (a : (π₀ J).obj (F i)) :
    (pointwiseSumComponentsEquiv F).symm ⟨i, a⟩ = (π₀ J).map (pointwiseSumι F i) a := rfl

/-- The inverse sends a tagged summand class to the class of its tagged section. -/
theorem pointwiseSumComponentsEquiv_symm_ι (F : I → Sheaf J (Type w))
    (U : Cᵒᵖ) (i : I) (s : (F i).obj.obj U) :
    (pointwiseSumComponentsEquiv F).symm ⟨i, colimit.ι (F i).obj U s⟩ =
      colimit.ι (pointwiseSum F).obj U ⟨i, s⟩ := by
  rw [pointwiseSumComponentsEquiv_symm_apply]
  exact ConcreteCategory.congr_hom (colimit.ι_map (pointwiseSumι F i).hom U) s

/-- The class of a tagged section goes to its tag and its class within the summand. -/
theorem pointwiseSumComponentsEquiv_ι (F : I → Sheaf J (Type w))
    (U : Cᵒᵖ) (i : I) (s : (F i).obj.obj U) :
    pointwiseSumComponentsEquiv F (colimit.ι (pointwiseSum F).obj U ⟨i, s⟩) =
      ⟨i, colimit.ι (F i).obj U s⟩ := by
  apply (pointwiseSumComponentsEquiv F).symm.injective
  rw [Equiv.symm_apply_apply, pointwiseSumComponentsEquiv_symm_ι]

/-- The comparison is natural under a family of maps on the summands. On the tagged side
keep the index and apply the component map of the indicated morphism. -/
theorem pointwiseSumComponentsEquiv_natural {F G : I → Sheaf J (Type w)}
    (f : ∀ i, F i ⟶ G i) (a : (π₀ J).obj (pointwiseSum F)) :
    pointwiseSumComponentsEquiv G ((π₀ J).map (pointwiseSumMap f) a) =
      ⟨(pointwiseSumComponentsEquiv F a).1,
        (π₀ J).map (f (pointwiseSumComponentsEquiv F a).1)
          (pointwiseSumComponentsEquiv F a).2⟩ := by
  obtain ⟨U, ⟨i, s⟩, rfl⟩ := Types.jointly_surjective' (F := (pointwiseSum F).obj) a
  have h : (π₀ J).map (pointwiseSumMap f)
      (colimit.ι (pointwiseSum F).obj U ⟨i, s⟩) =
      colimit.ι (pointwiseSum G).obj U ⟨i, (f i).hom.app U s⟩ :=
    (ConcreteCategory.congr_hom (colimit.ι_map (pointwiseSumMap f).hom U) ⟨i, s⟩).trans
      (congrArg (colimit.ι (pointwiseSum G).obj U) (pointwiseSumMap_app f U i s))
  rw [h, pointwiseSumComponentsEquiv_ι, pointwiseSumComponentsEquiv_ι]
  exact congrArg (Sigma.mk i) (ConcreteCategory.congr_hom (colimit.ι_map (f i).hom U) s).symm

/-- When each summand has terminal components, the components of the sum are indexed by
its original labels. -/
def pointwiseSumComponentIndexEquiv (F : I → Sheaf J (Type w))
    (connected : ∀ i, IsTerminal ((π₀ J).obj (F i))) :
    (π₀ J).obj (pointwiseSum F) ≃ I :=
  (pointwiseSumComponentsEquiv F).trans
    { toFun := Sigma.fst
      invFun := fun i ↦ ⟨i, (connected i).from (PUnit : Type w) PUnit.unit⟩
      left_inv := by
        rintro ⟨i, a⟩
        apply congrArg (Sigma.mk i)
        exact ConcreteCategory.congr_hom
          ((connected i).hom_ext ((connected i).from (PUnit : Type w))
            (TypeCat.ofHom (fun _ : PUnit ↦ a))) PUnit.unit
      right_inv := fun _ ↦ rfl }

/-- For summands with terminal components, the class of a tagged section maps to its label. -/
theorem pointwiseSumComponentIndexEquiv_ι (F : I → Sheaf J (Type w))
    (connected : ∀ i, IsTerminal ((π₀ J).obj (F i))) (U : Cᵒᵖ) (i : I) (s : (F i).obj.obj U) :
    pointwiseSumComponentIndexEquiv F connected (colimit.ι (pointwiseSum F).obj U ⟨i, s⟩) = i :=
  congrArg Sigma.fst (pointwiseSumComponentsEquiv_ι F U i s)

end CategoryTheory.Sheaf
