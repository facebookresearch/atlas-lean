/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.NatTrans.CartesianMorphisms
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Tests for morphisms with a Cartesian naturality square

In a preorder, a commutative square is a pullback exactly when every common lower bound of the
two objects over the corner lies below the source. For the unit of the closure `![0, 2, 2, 3]` on
the chain `Fin 4`, the morphisms `0 ≤ y`, `2 ≤ 3` and the identities have pullback naturality
squares, while `1 ≤ 2` and `1 ≤ 3` do not; the class is therefore neither everything nor only the
isomorphisms. The abstract examples state the diagonal of a square from a morphism inverted by
`T` to a morphism of `η.cartesianMorphisms`, its two triangles and its uniqueness.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace MathlibExtTest.CartesianMorphisms

section Preorder

variable {α : Type*} [Preorder α]

/-- In a preorder, a square is a pullback when every common lower bound of `X` and `Y` lies
below `P`. -/
theorem isPullback_of_forall_le {P X Y Z : α} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) (h : ∀ T : α, T ≤ X → T ≤ Y → T ≤ P) : IsPullback fst snd f g :=
  IsPullback.mk' (Subsingleton.elim _ _) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
    (fun T a b _ ↦ ⟨homOfLE (h T (leOfHom a) (leOfHom b)), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩)

/-- In a preorder, every common lower bound of `X` and `Y` lies below the source of a pullback
square. -/
theorem le_of_isPullback {P X Y Z : α} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) {T : α} (hX : T ≤ X) (hY : T ≤ Y) : T ≤ P :=
  leOfHom (h.lift (homOfLE hX) (homOfLE hY) (Subsingleton.elim _ _))

/-- In a preorder, a morphism `X ⟶ Y` with `Y ≤ X` is an isomorphism. -/
theorem isIso_of_le {X Y : α} (f : X ⟶ Y) (h : Y ≤ X) : IsIso f :=
  ⟨⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end Preorder

section Lifting

universe v u

variable {C : Type u} [Category.{v} C] {T : C ⥤ C} (η : 𝟭 C ⟶ T)
  {A B X Y : C} {e : A ⟶ B} {m : X ⟶ Y} {u : A ⟶ X} {v : B ⟶ Y}

-- The diagonal of a square from a `T`-inverted morphism to a Cartesian one, and its two
-- triangles; any other diagonal is equal to it.
example [IsIso (T.map e)] (hm : η.cartesianMorphisms m) (sq : CommSq u e m v) :
    e ≫ NatTrans.liftOfCartesian η hm sq = u ∧ NatTrans.liftOfCartesian η hm sq ≫ m = v ∧
      NatTrans.liftOfCartesian η hm sq ≫ η.app X = η.app B ≫ inv (T.map e) ≫ T.map u :=
  ⟨NatTrans.comp_liftOfCartesian η hm sq, NatTrans.liftOfCartesian_comp η hm sq,
    NatTrans.liftOfCartesian_comp_app η hm sq⟩

example [IsIso (T.map e)] (hm : η.cartesianMorphisms m) (sq : CommSq u e m v) (l₁ l₂ : B ⟶ X)
    (h₁ : e ≫ l₁ = u) (h₂ : l₁ ≫ m = v) (h₃ : e ≫ l₂ = u) (h₄ : l₂ ≫ m = v) : l₁ = l₂ :=
  (NatTrans.eq_liftOfCartesian η hm sq l₁ h₁ h₂).trans
    (NatTrans.eq_liftOfCartesian η hm sq l₂ h₃ h₄).symm

example [IsIso (T.map e)] (sq : CommSq u e m v) :
    v ≫ η.app Y = (η.app B ≫ inv (T.map e) ≫ T.map u) ≫ T.map m :=
  NatTrans.liftOfCartesian_condition η sq

example [IsIso (T.map e)] (hm : η.cartesianMorphisms m) : HasLiftingProperty e m :=
  NatTrans.hasLiftingProperty_of_cartesianMorphisms η hm

end Lifting

/-- The closure `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`, `3 ↦ 3` on `Fin 4`. -/
def closureFn : Fin 4 → Fin 4 := ![0, 2, 2, 3]

theorem closureFn_monotone : Monotone closureFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem le_closureFn (x : Fin 4) : x ≤ closureFn x := by
  fin_cases x <;> decide

abbrev closure : Fin 4 ⥤ Fin 4 := closureFn_monotone.functor

/-- The unit `x ≤ closureFn x` of the closure. -/
def unit : 𝟭 (Fin 4) ⟶ closure where
  app x := homOfLE (le_closureFn x)
  naturality _ _ _ := Subsingleton.elim _ _

/-- A morphism `x ⟶ y` of `Fin 4` has a pullback `unit`-square exactly when every common lower
bound of `y` and `closureFn x` lies below `x`. -/
theorem unit_cartesian_iff {x y : Fin 4} (f : x ⟶ y) :
    unit.cartesianMorphisms f ↔ ∀ T : Fin 4, T ≤ y → T ≤ closureFn x → T ≤ x :=
  ⟨fun h _ hy hx ↦ le_of_isPullback h hy hx, fun h ↦ isPullback_of_forall_le _ _ _ _ h⟩

theorem cartesian_zero_one : unit.cartesianMorphisms (homOfLE (by decide : (0 : Fin 4) ≤ 1)) :=
  (unit_cartesian_iff _).2 (by decide)

theorem cartesian_two_three : unit.cartesianMorphisms (homOfLE (by decide : (2 : Fin 4) ≤ 3)) :=
  (unit_cartesian_iff _).2 (by decide)

theorem not_cartesian_one_two :
    ¬ unit.cartesianMorphisms (homOfLE (by decide : (1 : Fin 4) ≤ 2)) := by
  rw [unit_cartesian_iff]
  decide

theorem not_cartesian_one_three :
    ¬ unit.cartesianMorphisms (homOfLE (by decide : (1 : Fin 4) ≤ 3)) := by
  rw [unit_cartesian_iff]
  decide

-- The membership condition, and the instances by name.
example {x y : Fin 4} (f : x ⟶ y) : unit.cartesianMorphisms f ↔
    IsPullback ((𝟭 (Fin 4)).map f) (unit.app x) (unit.app y) (closure.map f) :=
  NatTrans.cartesianMorphisms_iff f

example : unit.cartesianMorphisms.IsMultiplicative ∧
    unit.cartesianMorphisms.HasOfPostcompProperty unit.cartesianMorphisms ∧
      unit.cartesianMorphisms.IsStableUnderRetracts :=
  ⟨NatTrans.cartesianMorphisms_isMultiplicative unit,
    NatTrans.cartesianMorphisms_hasOfPostcompProperty unit,
    NatTrans.cartesianMorphisms_isStableUnderRetracts unit⟩

example : (NatTrans.cartesianMorphisms (𝟙 (𝟭 (Fin 4)))).IsStableUnderBaseChange :=
  NatTrans.cartesianMorphisms_isStableUnderBaseChange _

-- The class is closed under composition: `0 ≤ 2` followed by `2 ≤ 3`.
example : unit.cartesianMorphisms (homOfLE (by decide : (0 : Fin 4) ≤ 2) ≫
    homOfLE (by decide : (2 : Fin 4) ≤ 3)) :=
  unit.cartesianMorphisms.comp_mem _ _ ((unit_cartesian_iff _).2 (by decide)) cartesian_two_three

-- Left cancellation: `2 ≤ 3` and the composite `1 ≤ 3` do not both have pullback squares, as the
-- conclusion `1 ≤ 2` would follow.
example : ¬ unit.cartesianMorphisms (homOfLE (by decide : (1 : Fin 4) ≤ 2) ≫
    homOfLE (by decide : (2 : Fin 4) ≤ 3)) := fun h ↦
  not_cartesian_one_two (unit.cartesianMorphisms.of_postcomp _ _ cartesian_two_three h)

-- Every identity is in the class, as an instance of `IsMultiplicative`.
example (x : Fin 4) : unit.cartesianMorphisms (𝟙 x) := unit.cartesianMorphisms.id_mem x

-- Retracts: a morphism isomorphic in the arrow category to `0 ≤ 1` has a pullback square.
example {x y : Fin 4} (f : x ⟶ y)
    (r : RetractArrow f (homOfLE (by decide : (0 : Fin 4) ≤ 1))) : unit.cartesianMorphisms f :=
  unit.cartesianMorphisms.of_retract r cartesian_zero_one

-- Invertible components: the unit is an identity at `0` and at `3`.
example : unit.cartesianMorphisms (homOfLE (by decide : (0 : Fin 4) ≤ 3)) :=
  have : IsIso (unit.app 0) := isIso_of_le _ (by decide)
  have : IsIso (unit.app 3) := isIso_of_le _ (by decide)
  NatTrans.cartesianMorphisms_of_isIso_app unit _

-- The unit is not equifibered, while the identity transformation of `closure` is.
example : ¬ NatTrans.Equifibered unit := fun h ↦
  not_cartesian_one_two (((NatTrans.equifibered_iff_cartesianMorphisms_eq_top unit).1 h) ▸
    MorphismProperty.top_apply _)

example : NatTrans.cartesianMorphisms (𝟙 closure) = ⊤ :=
  (NatTrans.equifibered_iff_cartesianMorphisms_eq_top _).1 (NatTrans.Equifibered.of_isIso _)

-- Composing with a natural isomorphism does not change the class.
example : NatTrans.cartesianMorphisms (unit ≫ (Iso.refl closure).hom) =
    unit.cartesianMorphisms :=
  NatTrans.cartesianMorphisms_comp_of_isIso unit (Iso.refl closure).hom

/-- The inclusion `0 ↦ 1`, `1 ↦ 2` of `Fin 2` into `Fin 4`. -/
def middleFn : Fin 2 → Fin 4 := ![1, 2]

theorem middleFn_monotone : Monotone middleFn := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

-- Whiskering by the inclusion of `{1, 2}` reflects the failure at `1 ≤ 2`.
example : ¬ (Functor.whiskerLeft middleFn_monotone.functor unit).cartesianMorphisms
    (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := by
  rw [NatTrans.cartesianMorphisms_whiskerLeft]
  exact not_cartesian_one_two

end MathlibExtTest.CartesianMorphisms
