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

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext

/-!
# Independent bicategory universe lifts

Objects, one-cells and two-cells are lifted independently. The hom categories
reuse the native `ULiftHomULiftCategory.equiv`; all original weak unitors and
associators are retained. The chosen up and down maps strictly preserve the
operations and compose to the complete identity pseudofunctors in both orders,
including their unit and composition comparison isomorphisms.

The lifted bicategory is a value, not a global instance on `ULift B`.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

attribute [local instance] uliftCategory

/-- Lift objects, one-cells and two-cells independently, retaining weak coherence. -/
@[instance_reducible]
def universeLiftBicategory.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    Bicategory.{max w wL, max v vL} (ULift.{uL} B) := by
  letI : Bicategory.{w, v} B := b
  let cs : CategoryStruct.{max v vL} (ULift.{uL} B) := {
    Hom := fun a c => ULiftHom.{wL} (ULift.{vL} (a.down ⟶ c.down))
    id := fun a => ULiftHom.objUp (ULift.up (𝟙 a.down))
    comp := fun {_ _ _} f g =>
      ULiftHom.objUp (ULift.up (f.objDown.down ≫ g.objDown.down)) }
  letI : CategoryStruct.{max v vL} (ULift.{uL} B) := cs
  let liftIso {a c : ULift.{uL} B} {f g : a.down ⟶ c.down} (I : f ≅ g) :
      (ULiftHom.objUp (ULift.up f) : a ⟶ c) ≅
        (ULiftHom.objUp (ULift.up g) : a ⟶ c) :=
    (@ULiftHomULiftCategory.equiv.{wL, vL, w, v}
      (a.down ⟶ c.down) (@Bicategory.homCategory B b a.down c.down)).functor.mapIso I
  exact {
    toCategoryStruct := cs
    homCategory := fun a c =>
      @ULiftHom.category (ULift.{vL} (a.down ⟶ c.down))
        (@uliftCategory (a.down ⟶ c.down) (@Bicategory.homCategory B b a.down c.down))
    whiskerLeft := fun {_ _ _} f {_ _} η => ULift.up (f.objDown.down ◁ η.down)
    whiskerRight := fun {_ _ _} {_ _} η g => ULift.up (η.down ▷ g.objDown.down)
    associator := fun {_ _ _ _} f g h =>
      liftIso (α_ f.objDown.down g.objDown.down h.objDown.down)
    leftUnitor := fun {_ _} f => liftIso (λ_ f.objDown.down)
    rightUnitor := fun {_ _} f => liftIso (ρ_ f.objDown.down)
    whiskerLeft_id := by
      intro a c d f g
      apply ULift.ext
      exact @Bicategory.whiskerLeft_id B b a.down c.down d.down
        f.objDown.down g.objDown.down
    whiskerLeft_comp := by
      intro a c d f g h i η θ
      apply ULift.ext
      exact @Bicategory.whiskerLeft_comp B b a.down c.down d.down
        f.objDown.down g.objDown.down h.objDown.down i.objDown.down η.down θ.down
    id_whiskerLeft := by
      intro a c f g η
      apply ULift.ext
      exact @Bicategory.id_whiskerLeft B b a.down c.down
        f.objDown.down g.objDown.down η.down
    comp_whiskerLeft := by
      intro a c d e f g h h' η
      apply ULift.ext
      exact @Bicategory.comp_whiskerLeft B b a.down c.down d.down e.down
        f.objDown.down g.objDown.down h.objDown.down h'.objDown.down η.down
    id_whiskerRight := by
      intro a c d f g
      apply ULift.ext
      exact @Bicategory.id_whiskerRight B b a.down c.down d.down
        f.objDown.down g.objDown.down
    comp_whiskerRight := by
      intro a c d f g h η θ i
      apply ULift.ext
      exact @Bicategory.comp_whiskerRight B b a.down c.down d.down
        f.objDown.down g.objDown.down h.objDown.down η.down θ.down i.objDown.down
    whiskerRight_id := by
      intro a c f g η
      apply ULift.ext
      exact @Bicategory.whiskerRight_id B b a.down c.down
        f.objDown.down g.objDown.down η.down
    whiskerRight_comp := by
      intro a c d e f f' η g h
      apply ULift.ext
      exact @Bicategory.whiskerRight_comp B b a.down c.down d.down e.down
        f.objDown.down f'.objDown.down η.down g.objDown.down h.objDown.down
    whisker_assoc := by
      intro a c d e f g g' η h
      apply ULift.ext
      exact @Bicategory.whisker_assoc B b a.down c.down d.down e.down
        f.objDown.down g.objDown.down g'.objDown.down η.down h.objDown.down
    whisker_exchange := by
      intro a c d f g h i η θ
      apply ULift.ext
      exact @Bicategory.whisker_exchange B b a.down c.down d.down
        f.objDown.down g.objDown.down h.objDown.down i.objDown.down η.down θ.down
    pentagon := by
      intro a c d e z f g h i
      apply ULift.ext
      exact @Bicategory.pentagon B b a.down c.down d.down e.down z.down
        f.objDown.down g.objDown.down h.objDown.down i.objDown.down
    triangle := by
      intro a c d f g
      apply ULift.ext
      exact @Bicategory.triangle B b a.down c.down d.down
        f.objDown.down g.objDown.down }

/-- The native up pseudofunctor, strict on operations but preserving weak coherence. -/
def universeLiftUp.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    Pseudofunctor B (ULift.{uL} B) := by
  letI : Bicategory.{w, v} B := b
  letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  let homUp (a c : B) : (a ⟶ c) ⥤
      ((ULift.up a : ULift.{uL} B) ⟶ (ULift.up c : ULift.{uL} B)) :=
    (@ULiftHomULiftCategory.equiv.{wL, vL, w, v}
      (a ⟶ c) (@Bicategory.homCategory B b a c)).functor
  let pre : PrelaxFunctor B (ULift.{uL} B) :=
    PrelaxFunctor.mkOfHomFunctors ULift.up homUp
  let core : StrictPseudofunctorCore B (ULift.{uL} B) := {
    toPrelaxFunctor := pre
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intro a c d f g g' η
      change (ULift.up (f ◁ η) : ULift.{wL} ((f ≫ g) ⟶ (f ≫ g'))) =
        ULift.up (𝟙 (f ≫ g) ≫ (f ◁ η) ≫ 𝟙 (f ≫ g'))
      apply ULift.ext
      simp only [Category.id_comp, Category.comp_id]
    map₂_whisker_right := by
      intro a c d f f' η g
      change (ULift.up (η ▷ g) : ULift.{wL} ((f ≫ g) ⟶ (f' ≫ g))) =
        ULift.up (𝟙 (f ≫ g) ≫ (η ▷ g) ≫ 𝟙 (f' ≫ g))
      apply ULift.ext
      simp only [Category.id_comp, Category.comp_id]
    map₂_left_unitor := by
      intro a c f
      change (ULift.up ((λ_ f).hom) : ULift.{wL} ((𝟙 a ≫ f) ⟶ f)) =
        ULift.up (𝟙 (𝟙 a ≫ f) ≫ (λ_ f).hom)
      apply ULift.ext
      simp only [Category.id_comp]
    map₂_right_unitor := by
      intro a c f
      change (ULift.up ((ρ_ f).hom) : ULift.{wL} ((f ≫ 𝟙 c) ⟶ f)) =
        ULift.up (𝟙 (f ≫ 𝟙 c) ≫ (ρ_ f).hom)
      apply ULift.ext
      simp only [Category.id_comp]
    map₂_associator := by
      intro a c d e f g h
      change (ULift.up ((α_ f g h).hom) :
          ULift.{wL} (((f ≫ g) ≫ h) ⟶ (f ≫ (g ≫ h)))) =
        ULift.up (𝟙 ((f ≫ g) ≫ h) ≫ (α_ f g h).hom ≫ 𝟙 (f ≫ (g ≫ h)))
      apply ULift.ext
      simp only [Category.id_comp, Category.comp_id] }
  exact (StrictPseudofunctor.mk' core).toStrictlyUnitaryPseudofunctor.toPseudofunctor

/-- The native down pseudofunctor recovers both components of the original coherence. -/
def universeLiftDown.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    Pseudofunctor (ULift.{uL} B) B := by
  letI : Bicategory.{w, v} B := b
  letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  let homDown (a c : ULift.{uL} B) : (a ⟶ c) ⥤ (a.down ⟶ c.down) :=
    (@ULiftHomULiftCategory.equiv.{wL, vL, w, v}
      (a.down ⟶ c.down) (@Bicategory.homCategory B b a.down c.down)).inverse
  let pre : PrelaxFunctor (ULift.{uL} B) B :=
    PrelaxFunctor.mkOfHomFunctors ULift.down homDown
  let core : StrictPseudofunctorCore (ULift.{uL} B) B := {
    toPrelaxFunctor := pre
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
    map₂_whisker_left := by
      intro a c d f g g' η
      change (f.objDown.down ◁ η.down :
          (f.objDown.down ≫ g.objDown.down) ⟶ (f.objDown.down ≫ g'.objDown.down)) =
        𝟙 (f.objDown.down ≫ g.objDown.down) ≫
          (f.objDown.down ◁ η.down) ≫ 𝟙 (f.objDown.down ≫ g'.objDown.down)
      simp only [Category.id_comp, Category.comp_id]
    map₂_whisker_right := by
      intro a c d f f' η g
      change (η.down ▷ g.objDown.down :
          (f.objDown.down ≫ g.objDown.down) ⟶ (f'.objDown.down ≫ g.objDown.down)) =
        𝟙 (f.objDown.down ≫ g.objDown.down) ≫
          (η.down ▷ g.objDown.down) ≫ 𝟙 (f'.objDown.down ≫ g.objDown.down)
      simp only [Category.id_comp, Category.comp_id]
    map₂_left_unitor := by
      intro a c f
      change ((λ_ f.objDown.down).hom : (𝟙 a.down ≫ f.objDown.down) ⟶ f.objDown.down) =
        𝟙 (𝟙 a.down ≫ f.objDown.down) ≫ (λ_ f.objDown.down).hom
      simp only [Category.id_comp]
    map₂_right_unitor := by
      intro a c f
      change ((ρ_ f.objDown.down).hom : (f.objDown.down ≫ 𝟙 c.down) ⟶ f.objDown.down) =
        𝟙 (f.objDown.down ≫ 𝟙 c.down) ≫ (ρ_ f.objDown.down).hom
      simp only [Category.id_comp]
    map₂_associator := by
      intro a c d e f g h
      change ((α_ f.objDown.down g.objDown.down h.objDown.down).hom :
          (f.objDown.down ≫ g.objDown.down) ≫ h.objDown.down ⟶
            f.objDown.down ≫ (g.objDown.down ≫ h.objDown.down)) =
        𝟙 ((f.objDown.down ≫ g.objDown.down) ≫ h.objDown.down) ≫
          (α_ f.objDown.down g.objDown.down h.objDown.down).hom ≫
          𝟙 (f.objDown.down ≫ (g.objDown.down ≫ h.objDown.down))
      simp only [Category.id_comp, Category.comp_id] }
  exact (StrictPseudofunctor.mk' core).toStrictlyUnitaryPseudofunctor.toPseudofunctor

/-- The up map is faithful on every actual native hom category. -/
theorem universeLiftUp_locallyFaithful.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    ∀ a c : B, Functor.Faithful
      ((universeLiftUp.{w, v, u, wL, vL, uL} B b).toPrelaxFunctor.mapFunctor a c) := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  intro a c
  exact {
    map_injective := by
      intro f g η θ h
      exact congrArg ULift.down h }

/-- The down map is faithful on every actual native hom category. -/
theorem universeLiftDown_locallyFaithful.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    ∀ a c : ULift.{uL} B, Functor.Faithful
      ((universeLiftDown.{w, v, u, wL, vL, uL} B b).toPrelaxFunctor.mapFunctor a c) := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  intro a c
  exact {
    map_injective := by
      intro f g η θ h
      exact ULift.ext h }

/-- The chosen up/down maps compose to the whole identity pseudofunctor,
including its unit and composition comparison Isos. -/
theorem universeLiftUp_comp_down.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    let bL : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    @Pseudofunctor.comp B b (ULift.{uL} B) bL B b
        (universeLiftUp.{w, v, u, wL, vL, uL} B b)
        (universeLiftDown.{w, v, u, wL, vL, uL} B b) =
      @Pseudofunctor.id B b := by
  let : Bicategory.{w, v} B := b
  let bL : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) := bL
  let U : @Pseudofunctor B b (ULift.{uL} B) bL :=
    universeLiftUp.{w, v, u, wL, vL, uL} B b
  let D : @Pseudofunctor (ULift.{uL} B) bL B b :=
    universeLiftDown.{w, v, u, wL, vL, uL} B b
  change U.comp D = Pseudofunctor.id B
  refine Pseudofunctor.ext' rfl (fun a => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · apply Iso.ext
    change (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) : (𝟙 a) ⟶ (𝟙 a)) = 𝟙 (𝟙 a)
    exact Category.id_comp _
  · apply Iso.ext
    change (𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) : (f ≫ g) ⟶ (f ≫ g)) = 𝟙 (f ≫ g)
    exact Category.id_comp _

/-- The chosen down/up maps compose to the whole lifted identity pseudofunctor,
with actual eta on objects and cells and both comparison Isos retained. -/
theorem universeLiftDown_comp_up.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    let bL : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    @Pseudofunctor.comp (ULift.{uL} B) bL B b (ULift.{uL} B) bL
        (universeLiftDown.{w, v, u, wL, vL, uL} B b)
        (universeLiftUp.{w, v, u, wL, vL, uL} B b) =
      @Pseudofunctor.id (ULift.{uL} B) bL := by
  let : Bicategory.{w, v} B := b
  let L := ULift.{uL} B
  let bL : Bicategory.{max w wL, max v vL} L :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  let : Bicategory.{max w wL, max v vL} L := bL
  let U : @Pseudofunctor B b L bL :=
    universeLiftUp.{w, v, u, wL, vL, uL} B b
  let D : @Pseudofunctor L bL B b :=
    universeLiftDown.{w, v, u, wL, vL, uL} B b
  let R : @Pseudofunctor L bL L bL := D.comp U
  change R = Pseudofunctor.id L
  have hObj : R.obj = (Pseudofunctor.id L).obj := by
    funext a
    change (ULift.up a.down : L) = a
    exact ULift.ext rfl
  have hMap {a c : L} (f : a ⟶ c) :
      HEq (R.map f) ((Pseudofunctor.id L).map f) := by
    change HEq
      (ULiftHom.objUp (ULift.up f.objDown.down) : a ⟶ c) f
    exact heq_of_eq (ULift.ext rfl)
  have hMap₂ {a c : L} {f g : a ⟶ c} (η : f ⟶ g) :
      HEq (R.map₂ η) ((Pseudofunctor.id L).map₂ η) := by
    change HEq (ULift.up η.down : f ⟶ g) η
    exact heq_of_eq (ULift.ext rfl)
  have hp : R.toPrelaxFunctor = (Pseudofunctor.id L).toPrelaxFunctor :=
    PrelaxFunctor.ext' hObj (fun f => hMap f) (fun η => hMap₂ η)
  refine Pseudofunctor.ext' hp (fun a => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · apply Iso.ext
    change (𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) : (𝟙 a) ⟶ (𝟙 a)) = 𝟙 (𝟙 a)
    exact Category.id_comp _
  · apply Iso.ext
    change (𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) : (f ≫ g) ⟶ (f ≫ g)) = 𝟙 (f ≫ g)
    exact Category.id_comp _

end CategoryTheory.Bicategory
