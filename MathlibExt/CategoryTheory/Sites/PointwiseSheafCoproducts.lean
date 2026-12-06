/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import MathlibExt.CategoryTheory.Sites.ConnectedSieve

/-!
# Pointwise coproducts of sheaves on locally connected sites

In a matching family of sections of a pointwise sum, the summand index is constant along
arrows of the covering sieve category. A connected covering sieve therefore gives a single
summand in which to glue. The resulting sheaf with its pointwise inclusions is the coproduct
in sheaves, without sheafifying.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf

open Limits Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}

/-- The literal sum of the underlying presheaves, with restrictions preserving the index. -/
@[implicit_reducible]
def pointwiseSumPresheaf (F : I → Sheaf J (Type w)) : Cᵒᵖ ⥤ Type w where
  obj U := Σ i : I, (F i).obj.obj U
  map f := TypeCat.ofHom (fun ⟨i, s⟩ ↦ ⟨i, (F i).obj.map f s⟩)
  map_id U := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, s⟩
    exact congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((F i).obj.map_id U) s)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, s⟩
    exact congrArg (Sigma.mk i) (ConcreteCategory.congr_hom ((F i).obj.map_comp f g) s)

/-- The pointwise sum is a sheaf when every covering sieve category is connected. -/
theorem isSheaf_pointwiseSumPresheaf [J.IsLocallyConnectedSite] (F : I → Sheaf J (Type w)) :
    Presheaf.IsSheaf J (pointwiseSumPresheaf F) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  let : IsConnected S.arrows.category :=
    GrothendieckTopology.IsLocallyConnectedSite.isConnected_of_mem S hS
  let index (a : S.arrows.category) : I := (x a.obj.hom a.property).1
  have preservesIndex (a b : S.arrows.category) (f : a ⟶ b) : index a = index b :=
    congrArg Sigma.fst (hx (𝟙 a.obj.left) f.hom.left a.property b.property (by simp))
  let anchor : S.arrows.category := Classical.arbitrary _
  let i := index anchor
  have eqIndex {Y : C} (f : Y ⟶ X) (hf : S f) : (x f hf).1 = i :=
    constant_of_preserves_morphisms index preservesIndex (S.arrows.categoryMk f hf) anchor
  let y : S.arrows.FamilyOfElements (F i).obj := fun Y f hf ↦
    cast (congrArg (fun j ↦ (F j).obj.obj (op Y)) (eqIndex f hf)) (x f hf).2
  have tagged {Y : C} (f : Y ⟶ X) (hf : S f) :
      (⟨i, y f hf⟩ : (pointwiseSumPresheaf F).obj (op Y)) = x f hf :=
    Sigma.ext (eqIndex f hf).symm (cast_heq _ _)
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ comm
    have h := hx g₁ g₂ hf₁ hf₂ comm
    rw [← tagged f₁ hf₁, ← tagged f₂ hf₂] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨s, hs, unique⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp (F i).property S hS y hy
  refine ⟨⟨i, s⟩, ?_, ?_⟩
  · intro Y f hf
    exact (congrArg (Sigma.mk i) (hs f hf)).trans (tagged f hf)
  · rintro ⟨j, t⟩ ht
    have hj : j = i :=
      (congrArg Sigma.fst (ht anchor.obj.hom anchor.property)).trans
        (eqIndex anchor.obj.hom anchor.property)
    subst j
    apply congrArg (Sigma.mk i)
    apply unique
    intro Y f hf
    exact eq_of_heq (Sigma.mk.inj ((ht f hf).trans (tagged f hf).symm)).2

/-- The literal pointwise sum regarded as a sheaf. -/
def pointwiseSum [J.IsLocallyConnectedSite] (F : I → Sheaf J (Type w)) : Sheaf J (Type w) :=
  ⟨pointwiseSumPresheaf F, isSheaf_pointwiseSumPresheaf F⟩

/-- The inclusion sending a section to the same section tagged by its summand index. -/
def pointwiseSumι [J.IsLocallyConnectedSite] (F : I → Sheaf J (Type w)) (i : I) :
    F i ⟶ pointwiseSum F :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun s : (F i).obj.obj U ↦
        (⟨i, s⟩ : (pointwiseSum F).obj.obj U))
     naturality := by intros; rfl }⟩

/-- The sheaf cofan for the pointwise sum, with literal pointwise inclusions. -/
def pointwiseSumCofan [J.IsLocallyConnectedSite] (F : I → Sheaf J (Type w)) : Cofan F :=
  Cofan.mk (pointwiseSum F) (pointwiseSumι F)

/-- The pointwise sum cofan is colimiting in sheaves. -/
noncomputable def pointwiseSumCofanIsColimit [J.IsLocallyConnectedSite]
    (F : I → Sheaf J (Type w)) : IsColimit (pointwiseSumCofan F) := by
  refine isColimitOfReflects (sheafToPresheaf J (Type w)) ?_
  apply evaluationJointlyReflectsColimits
  intro U
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U
  change IsColimit (E.mapCocone (pointwiseSumCofan F))
  let e := Discrete.compNatIsoDiscrete F E
  let c : Cofan (fun i ↦ (F i).obj.obj U) := (Cocone.precompose e.inv).obj
    (E.mapCocone (pointwiseSumCofan F))
  apply (IsColimit.precomposeHomEquiv e.symm _).1
  change IsColimit c
  exact ((Cofan.nonempty_isColimit_iff_bijective_fromSigma c).2
    (show Function.Bijective c.cofanTypes.fromSigma from (Equiv.refl _).bijective)).some

/-- Coproduct descent acts on a tagged section by the given morphism for that summand. -/
theorem pointwiseSumCofan_desc_apply [J.IsLocallyConnectedSite] (F : I → Sheaf J (Type w))
    {G : Sheaf J (Type w)} (f : ∀ i, F i ⟶ G) (U : Cᵒᵖ) (i : I) (s : (F i).obj.obj U) :
    ((pointwiseSumCofanIsColimit F).desc (Cofan.mk G f)).hom.app U ⟨i, s⟩ = (f i).hom.app U s :=
  congrArg (fun g : F i ⟶ G ↦ g.hom.app U s)
    ((pointwiseSumCofanIsColimit F).fac (Cofan.mk G f) (Discrete.mk i))

end CategoryTheory.Sheaf
