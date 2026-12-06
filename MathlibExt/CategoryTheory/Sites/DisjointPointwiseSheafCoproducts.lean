/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import MathlibExt.CategoryTheory.Sites.PointwiseSheafCoproducts

/-!
# Disjointness of pointwise sheaf coproducts

The self-pullback of a tagged inclusion is its summand and the pullback of different
inclusions is the literal empty sum. More generally, a section of the pullback of a map
against a tagged inclusion is a section whose image has that tag.
-/

@[expose] public section

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

open Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {I : Type w}
  [J.IsLocallyConnectedSite]

/-- The literal empty sum of sheaves. -/
def pointwiseEmpty : Sheaf J (Type w) :=
  pointwiseSum (fun i : PEmpty.{w + 1} ↦ i.elim)

/-- The literal empty sum is initial in sheaves. -/
def pointwiseEmptyIsInitial : IsInitial (pointwiseEmpty (J := J) : Sheaf J (Type w)) :=
  IsInitial.ofUniqueHom
    (fun X ↦ ⟨{ app := fun U ↦ TypeCat.ofHom
                  (fun s : (pointwiseEmpty (J := J)).obj.obj U ↦ (s.1 : PEmpty).elim)
                naturality := by
                  intro U V f
                  apply ConcreteCategory.hom_ext
                  intro s
                  exact (s.1 : PEmpty).elim }⟩)
    (by
      intro X f
      apply Sheaf.hom_ext
      ext U s
      exact (s.1 : PEmpty).elim)

/-- The self-pullback square of a tagged inclusion has the actual summand as its vertex,
with both projections the identity. -/
theorem isPullback_pointwiseSumι_self (F : I → Sheaf J (Type w)) (i : I) :
    IsPullback (𝟙 (F i)) (𝟙 (F i)) (pointwiseSumι F i) (pointwiseSumι F i) := by
  apply IsPullback.of_map_of_faithful (sheafToPresheaf J (Type w))
  apply IsPullback.of_forall_isPullback_app
  intro U
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨rfl, fun x y h ↦ h.1, ?_⟩
  intro x y h
  have h' : (⟨i, x⟩ : Σ j, (F j).obj.obj U) = ⟨i, y⟩ := h
  exact ⟨x, rfl, eq_of_heq (Sigma.mk.inj h').2⟩

/-- For different tags, the square with the literal empty sum and its unique maps to the
summands is a pullback. -/
theorem isPullback_pointwiseSumι_of_ne (F : I → Sheaf J (Type w)) {i j : I} (hij : i ≠ j) :
    IsPullback (pointwiseEmptyIsInitial.to (F i)) (pointwiseEmptyIsInitial.to (F j))
      (pointwiseSumι F i) (pointwiseSumι F j) := by
  apply IsPullback.of_map_of_faithful (sheafToPresheaf J (Type w))
  apply IsPullback.of_forall_isPullback_app
  intro U
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro s
    exact (s.1 : PEmpty).elim
  · intro s t _
    exact (s.1 : PEmpty).elim
  · intro x y h
    have h' : (⟨i, x⟩ : Σ k, (F k).obj.obj U) = ⟨j, y⟩ := h
    exact (hij (congrArg Sigma.fst h')).elim

/-- The literal inclusions give a disjoint coproduct in the native categorical sense. -/
theorem coproductDisjoint_pointwiseSum (F : I → Sheaf J (Type w)) : CoproductDisjoint F := by
  let : ∀ i, Mono ((pointwiseSumCofan F).inj i) := fun i ↦ by
    constructor
    intro X f g h
    apply Sheaf.hom_ext
    ext U s
    have h' : (⟨i, f.hom.app U s⟩ : Σ j, (F j).obj.obj U) = ⟨i, g.hom.app U s⟩ :=
      congrArg (fun k : X ⟶ pointwiseSum F ↦ k.hom.app U s) h
    exact eq_of_heq (Sigma.mk.inj h').2
  exact CoproductDisjoint.of_cofan (pointwiseSumCofanIsColimit F)
    (fun {i j} hij ↦ (isPullback_pointwiseSumι_of_ne F hij).cone)
    (fun hij ↦ (isPullback_pointwiseSumι_of_ne F hij).isLimit)
    (fun _ ↦ pointwiseEmptyIsInitial)

/-- On a section of the chosen pullback, the two projections satisfy the literal tagged
section equality. -/
theorem pullback_pointwiseSumι_tagged {F : I → Sheaf J (Type w)} {X : Sheaf J (Type w)}
    (f : X ⟶ pointwiseSum F) (i : I) (U : Cᵒᵖ)
    (s : (pullback f (pointwiseSumι F i)).obj.obj U) :
    f.hom.app U ((pullback.fst f (pointwiseSumι F i)).hom.app U s) =
      ⟨i, (pullback.snd f (pointwiseSumι F i)).hom.app U s⟩ :=
  congrArg (fun g : pullback f (pointwiseSumι F i) ⟶ pointwiseSum F ↦ g.hom.app U s)
    pullback.condition

/-- Evaluating the chosen pullback along a tagged inclusion selects exactly the sections whose
image has that tag. The forward map is the actual first pullback projection. -/
def pullbackPointwiseSumιSectionsEquiv {F : I → Sheaf J (Type w)} {X : Sheaf J (Type w)}
    (f : X ⟶ pointwiseSum F) (i : I) (U : Cᵒᵖ) :
    (pullback f (pointwiseSumι F i)).obj.obj U ≃
      {s : X.obj.obj U // (f.hom.app U s).1 = i} := by
  let E := sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U
  have hp := (IsPullback.of_hasPullback f (pointwiseSumι F i)).map E
  refine Equiv.ofBijective (fun s ↦ ⟨(pullback.fst f (pointwiseSumι F i)).hom.app U s,
    congrArg Sigma.fst (pullback_pointwiseSumι_tagged f i U s)⟩) ⟨?_, ?_⟩
  · intro s t h
    have h₁ : (pullback.fst f (pointwiseSumι F i)).hom.app U s =
        (pullback.fst f (pointwiseSumι F i)).hom.app U t := congrArg Subtype.val h
    apply Types.ext_of_isPullback hp h₁
    exact eq_of_heq (Sigma.mk.inj ((pullback_pointwiseSumι_tagged f i U s).symm.trans
      ((congrArg (f.hom.app U) h₁).trans (pullback_pointwiseSumι_tagged f i U t)))).2
  · rintro ⟨s, hs⟩
    let t := cast (congrArg (fun j ↦ (F j).obj.obj U) hs) (f.hom.app U s).2
    have htag : (⟨i, t⟩ : Σ j, (F j).obj.obj U) = f.hom.app U s :=
      Sigma.ext hs.symm (cast_heq _ _)
    obtain ⟨p, hp₁, _⟩ := Types.exists_of_isPullback hp s t htag.symm
    exact ⟨p, Subtype.ext hp₁⟩

/-- Reading the selected section through the equivalence gives the first projection. -/
@[simp]
theorem pullbackPointwiseSumιSectionsEquiv_val {F : I → Sheaf J (Type w)} {X : Sheaf J (Type w)}
    (f : X ⟶ pointwiseSum F) (i : I) (U : Cᵒᵖ)
    (s : (pullback f (pointwiseSumι F i)).obj.obj U) :
    (pullbackPointwiseSumιSectionsEquiv f i U s).val =
      (pullback.fst f (pointwiseSumι F i)).hom.app U s := rfl

end CategoryTheory.Sheaf
