/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Modal.Semantics
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.BooleanAlgebra

/-!
# Associative normal modal logic

Specialize CSLib's polyadic modal language to one binary diamond. A ternary frame has an
associative complex algebra when rebracketing two uses of its relation does not change the
accessible outputs. We define the frame semantics of `K₂` and `AK₂`, without formalizing
a proof calculus or the correspondence with varieties.

See Knudstorp, [*Diamonds and dominoes*](https://arxiv.org/abs/2506.16366v2), Section 2.
-/

@[expose] public section

namespace AssociativeModalLogic

universe u v

/-- The modal signature with one operation and two argument positions. -/
def signature : PFunctor where
  A := Unit
  B _ := Bool

/-- The two inputs of the binary modality, in left-to-right order. -/
def inputs {α : Type*} (a b : α) (i : Bool) : α := if i then b else a

private theorem inputs_eta {α : Type*} (f : Bool → α) : inputs (f false) (f true) = f := by
  funext i
  cases i <;> rfl

/-- The specialization of CSLib's modal formulas to one binary diamond. -/
abbrev Formula (V : Type u) := Cslib.Logic.Modal.Proposition signature V

/-- The specialization of CSLib's frames to one ternary relation. -/
abbrev Frame (X : Type v) := Cslib.Frame X signature

/-- Form a binary diamond whose left and right operands occupy distinct positions. -/
def binaryDiamond {V : Type u} (p q : Formula V) : Formula V := .triangle () (inputs p q)

/-- A Boolean algebra with an associative operation preserving finite joins in both arguments. -/
structure BooleanSemigroup (A : Type u) [BooleanAlgebra A] where
  /-- The binary operation. -/
  product : A → A → A
  /-- The operation preserves binary joins in its first argument. -/
  sup_left : ∀ a b c, product (a ⊔ b) c = product a c ⊔ product b c
  /-- The operation preserves binary joins in its second argument. -/
  sup_right : ∀ a b c, product a (b ⊔ c) = product a b ⊔ product a c
  /-- The operation preserves the empty join in its first argument. -/
  bot_left : ∀ a, product ⊥ a = ⊥
  /-- The operation preserves the empty join in its second argument. -/
  bot_right : ∀ a, product a ⊥ = ⊥
  /-- The binary operation is associative. -/
  assoc : ∀ a b c, product (product a b) c = product a (product b c)

namespace Frame

variable {X : Type v}

/-- Make a binary-diamond frame from an output-first ternary relation. -/
def ofRelation (R : X → X → X → Prop) : Frame X where
  r _ x args := R x (args false) (args true)

/-- The output-first ternary relation of a specialized frame. -/
def rel (F : Frame X) (x y z : X) : Prop := F.r () x (inputs y z)

/-- The two ways of composing two uses of the accessibility relation agree. -/
def IsAssociative (F : Frame X) : Prop :=
  ∀ x a b c, (∃ y, rel F x y c ∧ rel F y a b) ↔ ∃ z, rel F x a z ∧ rel F z b c

/-- The binary diamond acting on two subsets of a frame. -/
def diamond (F : Frame X) (A B : Set X) : Set X :=
  {x | ∃ y z, y ∈ A ∧ z ∈ B ∧ rel F x y z}

/-- Frame associativity lifts to associativity of the powerset product. -/
theorem diamond_assoc (F : Frame X) (h : IsAssociative F) (A B C : Set X) :
    diamond F (diamond F A B) C = diamond F A (diamond F B C) := by
  ext x
  constructor
  · rintro ⟨y, c, ⟨a, b, ha, hb, hab⟩, hc, hy⟩
    obtain ⟨z, hxa, hbc⟩ := (h x a b c).mp ⟨y, hy, hab⟩
    exact ⟨a, z, ha, ⟨b, c, hb, hc, hbc⟩, hxa⟩
  · rintro ⟨a, z, ha, ⟨b, c, hb, hc, hbc⟩, hxa⟩
    obtain ⟨y, hy, hab⟩ := (h x a b c).mpr ⟨z, hxa, hbc⟩
    exact ⟨y, c, ⟨a, b, ha, hb, hab⟩, hc, hy⟩

/-- The complex algebra of an associative frame, on the powerset of its points. -/
def complexAlgebra (F : Frame X) (h : IsAssociative F) : BooleanSemigroup (Set X) where
  product := diamond F
  sup_left A B C := by
    ext x
    change (∃ y z, (y ∈ A ∨ y ∈ B) ∧ z ∈ C ∧ rel F x y z) ↔
      x ∈ diamond F A C ∨ x ∈ diamond F B C
    constructor
    · rintro ⟨y, z, hy | hy, hz, hx⟩
      · exact Or.inl ⟨y, z, hy, hz, hx⟩
      · exact Or.inr ⟨y, z, hy, hz, hx⟩
    · rintro (⟨y, z, hy, hz, hx⟩ | ⟨y, z, hy, hz, hx⟩)
      · exact ⟨y, z, Or.inl hy, hz, hx⟩
      · exact ⟨y, z, Or.inr hy, hz, hx⟩
  sup_right A B C := by
    ext x
    change (∃ y z, y ∈ A ∧ (z ∈ B ∨ z ∈ C) ∧ rel F x y z) ↔
      x ∈ diamond F A B ∨ x ∈ diamond F A C
    constructor
    · rintro ⟨y, z, hy, hz | hz, hx⟩
      · exact Or.inl ⟨y, z, hy, hz, hx⟩
      · exact Or.inr ⟨y, z, hy, hz, hx⟩
    · rintro (⟨y, z, hy, hz, hx⟩ | ⟨y, z, hy, hz, hx⟩)
      · exact ⟨y, z, hy, Or.inl hz, hx⟩
      · exact ⟨y, z, hy, Or.inr hz, hx⟩
  bot_left A := by
    change diamond F ∅ A = ∅
    simp [diamond]
  bot_right A := by
    change diamond F A ∅ = ∅
    simp [diamond]
  assoc := diamond_assoc F h

/-- The ternary frame induced by multiplication in a semigroup. -/
def ofSemigroup (X : Type v) [Semigroup X] : Frame X := ofRelation (fun x y z ↦ x = y * z)

/-- A semigroup's multiplication induces an associative ternary frame. -/
theorem ofSemigroup_isAssociative (X : Type v) [Semigroup X] : IsAssociative (ofSemigroup X) := by
  intro x a b c
  change (∃ y, x = y * c ∧ y = a * b) ↔ ∃ z, x = a * z ∧ z = b * c
  constructor
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨b * c, mul_assoc a b c, rfl⟩
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨a * b, (mul_assoc a b c).symm, rfl⟩

end Frame

open Cslib.Logic.Modal (Model Satisfies modelsOfFrame)

/-- The generic CSLib satisfaction clause specializes to the powerset operation of the frame. -/
theorem satisfies_binaryDiamond {V : Type u} {X : Type v} (M : Model X signature V)
    (x : X) (p q : Formula V) : Satisfies M x (binaryDiamond p q) ↔
    x ∈ Frame.diamond M.toFrame {y | Satisfies M y p} {z | Satisfies M z q} := by
  change (∃ ws : Bool → X, M.r () x ws ∧ ∀ i : Bool, Satisfies M (ws i) (inputs p q i)) ↔
    ∃ y z, Satisfies M y p ∧ Satisfies M z q ∧ Frame.rel M.toFrame x y z
  constructor
  · rintro ⟨ws, hr, hs⟩
    refine ⟨ws false, ws true, hs false, hs true, ?_⟩
    unfold Frame.rel
    rw [inputs_eta]
    exact hr
  · rintro ⟨y, z, hp, hq, hr⟩
    exact ⟨inputs y z, hr, fun i ↦ match i with | false => hp | true => hq⟩

/-- The semantic presentation of `K₂`, using all binary-diamond frames in universe `v`. -/
def K2 {V : Type u} (φ : Formula V) : Prop :=
  ∀ (X : Type v) (F : Frame X), φ.valid (modelsOfFrame F)

/-- The semantic presentation of `AK₂`, using associative frames in universe `v`. -/
def AK2 {V : Type u} (φ : Formula V) : Prop :=
  ∀ (X : Type v) (F : Frame X), Frame.IsAssociative F → φ.valid (modelsOfFrame F)

end AssociativeModalLogic
