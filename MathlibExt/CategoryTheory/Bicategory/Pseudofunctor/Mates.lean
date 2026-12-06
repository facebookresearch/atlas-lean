/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod

/-!
# Pseudofunctors preserve adjunctions

Functoriality of mates at pseudofunctor level, Gurski Appendix A.2. Mathlib has
mate calculus in fixed bicategory and `mapAdjunction`; missing explicit transport
for units/counits and zigzag lemmas.

## Main definitions
* `mapUnit`, `mapCounit` — transport unit/counit along pseudofunctor via `mapId`,
  `mapComp` (`φ₂⁻¹·Fη·φ₀` and `φ₀⁻¹·Fε·φ₂`)
* `map₂_leftZigzag`, `map₂_rightZigzag` — adjunction-free halves for Gurski A.2
  item 1, proved independently of Mathlib `leftZigzag_map`
* `mapEquivalenceViaAdjunction` — image of adjoint equivalence keeping
  transported unit/counit on nose via `mapAdjunction`
* `mapAdjunction_comp`, `mapAdjunction_id`, `mapAdjunction_prodMap`,
  `mapAdjunction_unassoc` — `mapAdjunction` commutes with composition,
  identity, products, and reassociation

Implementation: unfold `leftZigzag`/`rightZigzag` and `bicategoricalComp` then `simp`,
generalizing to arbitrary 2-cells reusable for transformation level.
-/

@[expose] public section

namespace CategoryTheory
namespace Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The unit of the image adjunction `F.map f ⊣ F.map g`.

Given `η : 𝟙 _ ⟶ f ≫ g` in `B`, we form
`𝟙 (F.obj _) ⟶ F.map f ≫ F.map g` in `C` by precomposing with the inverse
unitor constraint `F.mapId` and postcomposing with the compositor `F.mapComp`.
This is Gurski's `φ₂⁻¹ · F η · φ₀` in Mathlib direction. -/
abbrev mapUnit (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) (g : b ⟶ a)
    (η : 𝟙 a ⟶ f ≫ g) : 𝟙 (F.obj a) ⟶ F.map f ≫ F.map g :=
  (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom

/-- The counit of the image adjunction `F.map f ⊣ F.map g`.

Given `ε : g ≫ f ⟶ 𝟙 _` in `B`, we form
`F.map g ≫ F.map f ⟶ 𝟙 (F.obj _)` in `C` by precomposing with the inverse
compositor and postcomposing with the unitor constraint. This is Gurski's
`φ₀⁻¹ · F ε · φ₂`. -/
abbrev mapCounit (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) (g : b ⟶ a)
    (ε : g ≫ f ⟶ 𝟙 b) : F.map g ≫ F.map f ⟶ 𝟙 (F.obj b) :=
  (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom

/-- How `F` acts on a left zigzag, conjugated by its constraints.

This is the adjunction-free version of Mathlib's `leftZigzag_map`. Whereas
Mathlib states it only for an adjunction's unit and counit, we state it for
arbitrary 2-cells so it can be reused in the mate calculus at the
transformation level later. The proof is the same `simp` script as Mathlib's,
independent re-authoring verified by matching definitional unfolding. -/
theorem map₂_leftZigzag (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) (g : b ⟶ a)
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag (mapUnit F f g η) (mapCounit F f g ε) =
      (F.mapId a).inv ▷ F.map f ⊗≫ (F.mapComp (𝟙 a) f).inv ≫
        F.map₂ (leftZigzag η ε) ≫
          (F.mapComp f (𝟙 b)).hom ⊗≫ F.map f ◁ (F.mapId b).hom := by
  simp [leftZigzag, mapUnit, mapCounit, bicategoricalComp]

/-- How `F` acts on a right zigzag, conjugated by its constraints.

Dual to `map₂_leftZigzag`. Mathlib provides `rightZigzag_map` for adjunctions;
we generalize to arbitrary 2-cells for independent reuse in MathlibExt. -/
theorem map₂_rightZigzag (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) (g : b ⟶ a)
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag (mapUnit F f g η) (mapCounit F f g ε) =
      F.map g ◁ (F.mapId a).inv ⊗≫ (F.mapComp g (𝟙 a)).inv ≫
        F.map₂ (rightZigzag η ε) ≫
          (F.mapComp (𝟙 b) g).hom ⊗≫ (F.mapId b).hom ▷ F.map g := by
  simp [rightZigzag, mapUnit, mapCounit, bicategoricalComp, F.map₂_iso_inv]

/-- Image of an adjoint equivalence under a pseudofunctor via `mapAdjunction`.

This keeps the transported unit and counit on the nose, using
`F.mapAdjunction e.toAdjunction`, rather than adjointifying a specified
equivalence as `Pseudofunctor.mapEquivalence` does. The two constructions differ
where it matters for tritransformation mate equations: this one preserves the
exact spelling of unit and counit required downstream, while the adjointified
version replaces the counit to force triangles.

Use this when unit/counit spellings must survive transport; use
`mapEquivalence` when only existence matters. -/
def mapEquivalenceViaAdjunction (F : B ⥤ᵖ C) {a b : B}
    (e : Bicategory.Equivalence a b) : Bicategory.Equivalence (F.obj a) (F.obj b) where
  hom := F.map e.hom
  inv := F.map e.inv
  unit := (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv
  counit := (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b
  left_triangle := Iso.ext (F.mapAdjunction e.toAdjunction).left_triangle

@[simp] lemma mapEquivalenceViaAdjunction_hom (F : B ⥤ᵖ C) {a b : B}
    (e : Bicategory.Equivalence a b) :
    (F.mapEquivalenceViaAdjunction e).hom = F.map e.hom := rfl

@[simp] lemma mapEquivalenceViaAdjunction_inv (F : B ⥤ᵖ C) {a b : B}
    (e : Bicategory.Equivalence a b) :
    (F.mapEquivalenceViaAdjunction e).inv = F.map e.inv := rfl

@[simp] lemma mapEquivalenceViaAdjunction_unit (F : B ⥤ᵖ C) {a b : B}
    (e : Bicategory.Equivalence a b) :
    (F.mapEquivalenceViaAdjunction e).unit =
      (F.mapId a).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv := rfl

@[simp] lemma mapEquivalenceViaAdjunction_counit (F : B ⥤ᵖ C) {a b : B}
    (e : Bicategory.Equivalence a b) :
    (F.mapEquivalenceViaAdjunction e).counit =
      (F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId b := rfl

/-! ## `mapAdjunction` functoriality -/

universe wa va ua wa' va' ua' wb vb ub wb' vb' ub' wc vc uc

section Comp

variable {A : Type ua} [Bicategory.{wa, va} A] {D : Type ub} [Bicategory.{wb, vb} D]
variable {E : Type uc} [Bicategory.{wc, vc} E]

/-- Mapping an adjunction through a composite pseudofunctor equals the composite
of the two mappings. -/
theorem mapAdjunction_comp (F : A ⥤ᵖ D) (G : D ⥤ᵖ E) {a b : A} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) :
    (F.comp G).mapAdjunction adj = G.mapAdjunction (F.mapAdjunction adj) := by
  ext
  · change mapUnit (F.comp G) f g adj.unit = mapUnit G (F.map f) (F.map g) (mapUnit F f g adj.unit)
    simp only [comp, PrelaxFunctor.comp, mapUnit, PrelaxFunctorStruct.comp_map₂,
      PrelaxFunctor.map₂_comp, Category.assoc]
    exact Category.assoc _ _ _
  · change mapCounit (F.comp G) f g adj.counit
      = mapCounit G (F.map f) (F.map g) (mapCounit F f g adj.counit)
    simp only [comp, PrelaxFunctor.comp, mapCounit, PrelaxFunctorStruct.comp_map₂,
      PrelaxFunctor.map₂_comp, Category.assoc]
    exact Category.assoc _ _ _

/-- The identity pseudofunctor maps an adjunction to itself. -/
theorem mapAdjunction_id {a b : A} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (Pseudofunctor.id A).mapAdjunction adj = adj := by
  ext
  · change mapUnit (Pseudofunctor.id A) f g adj.unit = adj.unit
    exact (Category.id_comp _).trans (Category.comp_id _)
  · change mapCounit (Pseudofunctor.id A) f g adj.counit = adj.counit
    exact (Category.id_comp _).trans (Category.comp_id _)

end Comp

section Prod

variable {A : Type ua} [Bicategory.{wa, va} A] {A' : Type ua'} [Bicategory.{wa', va'} A']
variable {D : Type ub} [Bicategory.{wb, vb} D] {D' : Type ub'} [Bicategory.{wb', vb'} D']

/-- Mapping a product adjunction through a product pseudofunctor splits
componentwise. -/
theorem mapAdjunction_prodMap (F : A ⥤ᵖ D) (G : A' ⥤ᵖ D') {a₁ b₁ : A} {a₂ b₂ : A'}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ a₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ a₂}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (prodMap F G).mapAdjunction (Bicategory.Adjunction.prod adj₁ adj₂)
      = Bicategory.Adjunction.prod (F.mapAdjunction adj₁) (G.mapAdjunction adj₂) := by
  ext <;> refine Prod.ext ?_ ?_ <;> rfl

end Prod

section Unassoc

variable {A : Type ua} [Bicategory.{wa, va} A] {A' : Type ua'} [Bicategory.{wa', va'} A']
variable {D : Type ub} [Bicategory.{wb, vb} D]

/-- Reassociation commutes with mapping product adjunctions. -/
theorem mapAdjunction_unassoc {a₁ b₁ : A} {a₂ b₂ : A'} {a₃ b₃ : D}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ a₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ a₂}
    {f₃ : a₃ ⟶ b₃} {g₃ : b₃ ⟶ a₃}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (adj₃ : f₃ ⊣ g₃) :
    (unassoc A A' D).mapAdjunction
        (Bicategory.Adjunction.prod adj₁ (Bicategory.Adjunction.prod adj₂ adj₃))
      = Bicategory.Adjunction.prod (Bicategory.Adjunction.prod adj₁ adj₂) adj₃ := by
  ext
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      first
        | rfl
        | exact (Category.id_comp _).trans (Category.comp_id _)
  · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      first
        | rfl
        | exact (Category.id_comp _).trans (Category.comp_id _)

end Unassoc

end Pseudofunctor
end CategoryTheory
