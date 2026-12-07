/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Functor

/-!
# Identity and composition of component Gray-functors

Composition uses the ordinary composite on objects and one-cells and the
actual composite strict hom functors in both higher dimensions. The
whiskering proofs retain the ordinary composition transports and the
three-cell endpoint transports. The whole tensorator comparison is mapped
with its two one-cell endpoint equalities and both two-cell comparisons;
heterogeneous equality of the isomorphism alone does not determine these
endpoints.
-/

@[expose] public section

namespace CategoryTheory.GrayFunctor

open Category Bicategory GrayCategoryStruct

universe uA vA wA uB vB wB uS vS wS xS uT vT wT xT uU vU wU xU uV vV wV xV

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

private theorem strict_map_heq
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B]
    {obj : A → B} (H : Gray.StrictFunctor A B obj)
    {a a' b b' : A} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') : HEq (H.map f) (H.map f') := by
  cases ha
  cases hb
  cases eq_of_heq hf
  rfl

private theorem strict_map₂_heq
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B]
    {obj : A → B} (H : Gray.StrictFunctor A B obj)
    {a a' b b' : A} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {Γ : f ⟶ g} {Γ' : f' ⟶ g'} (ha : a = a') (hb : b = b')
    (hf : HEq f f') (hg : HEq g g') (hΓ : HEq Γ Γ') :
    HEq (H.map₂ Γ) (H.map₂ Γ') := by
  cases ha
  cases hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hΓ
  rfl

private theorem strict_map₂Iso_heq
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B]
    {obj : A → B} (H : Gray.StrictFunctor A B obj)
    {a a' b b' : A} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {I : f ≅ g} {J : f' ≅ g'} (ha : a = a') (hb : b = b')
    (hf : HEq f f') (hg : HEq g g') (hI : HEq I J) :
    HEq (H.map₂Iso I) (H.map₂Iso J) := by
  cases ha
  cases hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hI
  rfl

private theorem whisker_eqToHom_heq
    {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
    {a a' b b' : A} (ha : a = a') (hb : b = b') {f g : a' ⟶ b'} (Γ : f ⟶ g) :
    HEq (eqToHom ha ◁ (Γ ▷ eqToHom hb.symm)) Γ := by
  cases ha
  cases hb
  have hr : HEq (Γ ▷ 𝟙 b) Γ := by
    rw [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso]
    exact (conj_eqToHom_iff_heq _ Γ
      (Bicategory.Strict.comp_id f) (Bicategory.Strict.comp_id g)).1 rfl
  have hl : HEq (𝟙 a ◁ (Γ ▷ 𝟙 b)) (Γ ▷ 𝟙 b) := by
    rw [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.leftUnitor_eqToIso]
    exact (conj_eqToHom_iff_heq _ (Γ ▷ 𝟙 b)
      (Bicategory.Strict.id_comp (f ≫ 𝟙 b))
      (Bicategory.Strict.id_comp (g ≫ 𝟙 b))).1 rfl
  exact hl.trans hr

private theorem cell_frame_heq
    {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
    {a a' b b' : A} (ha : a = a') (hb : b = b')
    {p q : a ⟶ b} {f g : a' ⟶ b'}
    (hp : p = eqToHom ha ≫ f ≫ eqToHom hb.symm)
    (hq : q = eqToHom ha ≫ g ≫ eqToHom hb.symm) (Γ : f ⟶ g) :
    HEq (eqToHom hp ≫ (eqToHom ha ◁ (Γ ▷ eqToHom hb.symm)) ≫ eqToHom hq.symm) Γ := by
  exact ((conj_eqToHom_iff_heq _ _ hp hq).1 rfl).trans (whisker_eqToHom_heq ha hb Γ)

variable {S : Type uS} [GrayCategory.{xS, wS, vS} S]
  {T : Type uT} [GrayCategory.{xT, wT, vT} T]
  {U : Type uU} [GrayCategory.{xU, wU, vU} U]
  {V : Type uV} [GrayCategory.{xV, wV, vV} V]

private theorem whiskerL_heq (F : GrayFunctor S T) {a b c : S}
    (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    HEq ((F.hom a c).map (f ◁ₖ α)) (F.toFunctor.map f ◁ₖ (F.hom b c).map α) :=
  (conj_eqToHom_iff_heq _ _ (F.toFunctor.map_comp f g)
    (F.toFunctor.map_comp f h)).1 (F.map_whiskerL f α)

private theorem whiskerR_heq (F : GrayFunctor S T) {a b c : S}
    {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    HEq ((F.hom a c).map (α ▷ₖ h)) ((F.hom a b).map α ▷ₖ F.toFunctor.map h) :=
  (conj_eqToHom_iff_heq _ _ (F.toFunctor.map_comp f h)
    (F.toFunctor.map_comp g h)).1 (F.map_whiskerR α h)

private theorem whiskerL₃_heq (F : GrayFunctor S T) {a b c : S}
    (f : a ⟶ b) {g h : b ⟶ c} {α β : g ⟶ h} (Γ : α ⟶ β) :
    HEq ((F.hom a c).map₂ (f ◁₃ₖ Γ)) (F.toFunctor.map f ◁₃ₖ (F.hom b c).map₂ Γ) :=
  (heq_of_eq (F.map_whiskerL₃ f Γ)).trans
    (cell_frame_heq (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f h)
      (F.map_whiskerL f α) (F.map_whiskerL f β) (F.toFunctor.map f ◁₃ₖ (F.hom b c).map₂ Γ))

private theorem whiskerR₃_heq (F : GrayFunctor S T) {a b c : S}
    {f g : a ⟶ b} {α β : f ⟶ g} (Γ : α ⟶ β) (h : b ⟶ c) :
    HEq ((F.hom a c).map₂ (Γ ▷₃ₖ h)) ((F.hom a b).map₂ Γ ▷₃ₖ F.toFunctor.map h) :=
  (heq_of_eq (F.map_whiskerR₃ Γ h)).trans
    (cell_frame_heq (F.toFunctor.map_comp f h) (F.toFunctor.map_comp g h)
      (F.map_whiskerR α h) (F.map_whiskerR β h) ((F.hom a b).map₂ Γ ▷₃ₖ F.toFunctor.map h))

private theorem comp_whiskerL_proof (F : GrayFunctor S T) (G : GrayFunctor T U)
    {a b c : S} (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c)).map ((F.hom a c).map (f ◁ₖ α)) =
      eqToHom ((F.toFunctor ⋙ G.toFunctor).map_comp f g) ≫
        ((F.toFunctor ⋙ G.toFunctor).map f ◁ₖ
          (G.hom (F.toFunctor.obj b) (F.toFunctor.obj c)).map ((F.hom b c).map α)) ≫
        eqToHom ((F.toFunctor ⋙ G.toFunctor).map_comp f h).symm := by
  apply (conj_eqToHom_iff_heq _ _
    ((F.toFunctor ⋙ G.toFunctor).map_comp f g)
    ((F.toFunctor ⋙ G.toFunctor).map_comp f h)).2
  exact (strict_map_heq (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c))
    (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f h) (whiskerL_heq F f α)).trans
      (whiskerL_heq G (F.toFunctor.map f) ((F.hom b c).map α))

private theorem comp_whiskerR_proof (F : GrayFunctor S T) (G : GrayFunctor T U)
    {a b c : S} {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c)).map ((F.hom a c).map (α ▷ₖ h)) =
      eqToHom ((F.toFunctor ⋙ G.toFunctor).map_comp f h) ≫
        ((G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map ((F.hom a b).map α) ▷ₖ
          (F.toFunctor ⋙ G.toFunctor).map h) ≫
        eqToHom ((F.toFunctor ⋙ G.toFunctor).map_comp g h).symm := by
  apply (conj_eqToHom_iff_heq _ _
    ((F.toFunctor ⋙ G.toFunctor).map_comp f h)
    ((F.toFunctor ⋙ G.toFunctor).map_comp g h)).2
  exact (strict_map_heq (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c))
    (F.toFunctor.map_comp f h) (F.toFunctor.map_comp g h) (whiskerR_heq F α h)).trans
      (whiskerR_heq G ((F.hom a b).map α) (F.toFunctor.map h))

/-- The identity Gray-functor retains every original cell and the entire tensorator. -/
def id (S : Type uS) [GrayCategory.{xS, wS, vS} S] : GrayFunctor S S where
  toFunctor := 𝟭 S
  hom a b := Gray.StrictFunctor.id
  map_whiskerL := by
    intro a b c f g h α
    change f ◁ₖ α = eqToHom rfl ≫ (f ◁ₖ α) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  map_whiskerR := by
    intro a b c f g α h
    change α ▷ₖ h = eqToHom rfl ≫ (α ▷ₖ h) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  map_whiskerL₃ := by
    intro a b c f g h α β Γ
    apply eq_of_heq
    exact (cell_frame_heq rfl rfl (by simp) (by simp) (f ◁₃ₖ Γ)).symm
  map_whiskerR₃ := by
    intro a b c f g α β Γ h
    apply eq_of_heq
    exact (cell_frame_heq rfl rfl (by simp) (by simp) (Γ ▷₃ₖ h)).symm
  map_tensorator η θ := by rfl

/-- Composition of full Gray-functors uses their actual strict hom composites. -/
def comp (F : GrayFunctor S T) (G : GrayFunctor T U) : GrayFunctor S U where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  hom a b := (F.hom a b).comp (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b))
  map_whiskerL := by
    intro a b c f g h α
    exact comp_whiskerL_proof F G f α
  map_whiskerR := by
    intro a b c f g α h
    exact comp_whiskerR_proof F G α h
  map_whiskerL₃ := by
    intro a b c f g h α β Γ
    apply eq_of_heq
    exact (strict_map₂_heq (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c))
      (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f h)
      (whiskerL_heq F f α) (whiskerL_heq F f β) (whiskerL₃_heq F f Γ)).trans
        ((whiskerL₃_heq G (F.toFunctor.map f) ((F.hom b c).map₂ Γ)).trans
          (cell_frame_heq ((F.toFunctor ⋙ G.toFunctor).map_comp f g)
            ((F.toFunctor ⋙ G.toFunctor).map_comp f h)
            (comp_whiskerL_proof F G f α) (comp_whiskerL_proof F G f β)
            ((F.toFunctor ⋙ G.toFunctor).map f ◁₃ₖ
              (G.hom (F.toFunctor.obj b) (F.toFunctor.obj c)).map₂ ((F.hom b c).map₂ Γ))).symm)
  map_whiskerR₃ := by
    intro a b c f g α β Γ h
    apply eq_of_heq
    exact (strict_map₂_heq (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c))
      (F.toFunctor.map_comp f h) (F.toFunctor.map_comp g h)
      (whiskerR_heq F α h) (whiskerR_heq F β h) (whiskerR₃_heq F Γ h)).trans
        ((whiskerR₃_heq G ((F.hom a b).map₂ Γ) (F.toFunctor.map h)).trans
          (cell_frame_heq ((F.toFunctor ⋙ G.toFunctor).map_comp f h)
            ((F.toFunctor ⋙ G.toFunctor).map_comp g h)
            (comp_whiskerR_proof F G α h) (comp_whiskerR_proof F G β h)
            ((G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map₂ ((F.hom a b).map₂ Γ) ▷₃ₖ
              (F.toFunctor ⋙ G.toFunctor).map h)).symm)
  map_tensorator := by
    intro a b c f f' g g' η θ
    change HEq
      ((G.hom (F.toFunctor.obj a) (F.toFunctor.obj c)).map₂Iso
        ((F.hom a c).map₂Iso (GrayCategory.tensorator η θ)))
      (GrayCategory.tensorator
        ((G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)).map ((F.hom a b).map η))
        ((G.hom (F.toFunctor.obj b) (F.toFunctor.obj c)).map ((F.hom b c).map θ)))
    have hs := (heq_of_eq ((F.hom a c).map_comp (η ▷ₖ g) (f' ◁ₖ θ))).trans
      (CategoryTheory.heq_comp (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f' g)
        (F.toFunctor.map_comp f' g') (whiskerR_heq F η g) (whiskerL_heq F f' θ))
    have ht := (heq_of_eq ((F.hom a c).map_comp (f ◁ₖ θ) (η ▷ₖ g'))).trans
      (CategoryTheory.heq_comp (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f g')
        (F.toFunctor.map_comp f' g') (whiskerL_heq F f θ) (whiskerR_heq F η g'))
    exact (strict_map₂Iso_heq (G.hom (F.toFunctor.obj a) (F.toFunctor.obj c))
      (F.toFunctor.map_comp f g) (F.toFunctor.map_comp f' g') hs ht
      (F.map_tensorator η θ)).trans
        (G.map_tensorator ((F.hom a b).map η) ((F.hom b c).map θ))

@[simp] theorem id_toFunctor (S : Type uS) [GrayCategory.{xS, wS, vS} S] :
    (id S).toFunctor = 𝟭 S := rfl

@[simp] theorem id_hom (S : Type uS) [GrayCategory.{xS, wS, vS} S] (a b : S) :
    (id S).hom a b = Gray.StrictFunctor.id := rfl

@[simp] theorem comp_toFunctor (F : GrayFunctor S T) (G : GrayFunctor T U) :
    (comp F G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp] theorem comp_hom (F : GrayFunctor S T) (G : GrayFunctor T U) (a b : S) :
    (comp F G).hom a b = (F.hom a b).comp (G.hom (F.toFunctor.obj a) (F.toFunctor.obj b)) := rfl

/-- Identity on the source preserves the entire Gray-functor datum. -/
@[simp] theorem id_comp (F : GrayFunctor S T) : comp (id S) F = F := by
  apply GrayFunctor.ext
  · exact Functor.id_comp F.toFunctor
  · intro a b
    apply heq_of_eq
    apply Gray.StrictFunctor.ext
    · intro p q f
      rfl
    · intro p q f g α
      rfl

/-- Identity on the target preserves every original strict hom map and operation equation. -/
@[simp] theorem comp_id (F : GrayFunctor S T) : comp F (id T) = F := by
  apply GrayFunctor.ext
  · exact Functor.comp_id F.toFunctor
  · intro a b
    apply heq_of_eq
    apply Gray.StrictFunctor.ext
    · intro p q f
      rfl
    · intro p q f g α
      rfl

/-- Associativity identifies the whole composite, including the higher operation proofs. -/
@[simp] theorem assoc (F : GrayFunctor S T) (G : GrayFunctor T U) (H : GrayFunctor U V) :
    comp (comp F G) H = comp F (comp G H) := by
  apply GrayFunctor.ext
  · exact Functor.assoc F.toFunctor G.toFunctor H.toFunctor
  · intro a b
    apply heq_of_eq
    apply Gray.StrictFunctor.ext
    · intro p q f
      rfl
    · intro p q f g α
      rfl

end CategoryTheory.GrayFunctor

#print axioms CategoryTheory.GrayFunctor.id
#print axioms CategoryTheory.GrayFunctor.comp
