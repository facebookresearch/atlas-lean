/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Logic.Relation

/-!
# The reachability quotient of a Kripke model

Mutually reachable worlds form one class. Reachability descends to a partial
order on the classes: reaching in both directions is precisely class equality.
If atom truth is constant on each class, the quotient projection is a
surjective bounded morphism from the model with reflexive-transitive
accessibility, not in general from the original one-step model.
-/

public section

namespace Cslib.Modal.KripkeModel

universe u v

variable {W : Type u} {Atom : Type v} (M : KripkeModel W Atom)

/-- Two worlds are equivalent when each is reachable from the other. -/
@[expose] def mutualReachabilitySetoid : Setoid W where
  r x y := Relation.ReflTransGen M.rel x y ∧ Relation.ReflTransGen M.rel y x
  iseqv := ⟨fun _ ↦ ⟨.refl, .refl⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h k ↦ ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

/-- The classes of mutually reachable worlds. -/
@[expose] def ReachabilityClass : Type u := Quotient M.mutualReachabilitySetoid

/-- The class of a world. -/
@[expose] def reachabilityClass (x : W) : M.ReachabilityClass :=
  Quotient.mk M.mutualReachabilitySetoid x

/-- Equality of classes is exactly mutual reachability. -/
theorem reachabilityClass_eq_iff (x y : W) : M.reachabilityClass x = M.reachabilityClass y ↔
    Relation.ReflTransGen M.rel x y ∧ Relation.ReflTransGen M.rel y x :=
  ⟨fun h ↦ @Quotient.exact W M.mutualReachabilitySetoid x y h,
    fun h ↦ @Quotient.sound W M.mutualReachabilitySetoid x y h⟩

/-- Reachability between classes, independent of both representatives. -/
@[expose] def condensationRel (c d : M.ReachabilityClass) : Prop :=
  Quotient.liftOn₂ c d (Relation.ReflTransGen M.rel) (by
    intro x y x' y' hx hy
    change Relation.ReflTransGen M.rel x x' ∧ Relation.ReflTransGen M.rel x' x at hx
    change Relation.ReflTransGen M.rel y y' ∧ Relation.ReflTransGen M.rel y' y at hy
    exact propext ⟨fun h ↦ hx.2.trans (h.trans hy.1), fun h ↦ hx.1.trans (h.trans hy.2)⟩)

/-- On classes of explicit worlds the induced relation reduces to reachability. -/
theorem condensationRel_class_iff (x y : W) :
    M.condensationRel (M.reachabilityClass x) (M.reachabilityClass y) ↔
      Relation.ReflTransGen M.rel x y := Iff.rfl

/-- Zero steps give reflexivity on classes. -/
theorem condensationRel_refl (c : M.ReachabilityClass) : M.condensationRel c c :=
  Quotient.inductionOn c fun _ ↦ Relation.ReflTransGen.refl

/-- Concatenation of paths gives transitivity on classes. -/
theorem condensationRel_trans (c d e : M.ReachabilityClass)
    (h : M.condensationRel c d) (k : M.condensationRel d e) : M.condensationRel c e := by
  revert h k
  refine Quotient.inductionOn₂ c d ?_
  intro x y
  refine Quotient.inductionOn e ?_
  intro z h k
  exact Relation.ReflTransGen.trans h k

/-- Reachability on classes is antisymmetric, without a finiteness assumption. -/
theorem condensationRel_antisymm (c d : M.ReachabilityClass)
    (h : M.condensationRel c d) (k : M.condensationRel d c) : c = d := by
  revert h k
  refine Quotient.inductionOn₂ c d ?_
  intro x y h k
  exact (M.reachabilityClass_eq_iff x y).mpr ⟨h, k⟩

/-- Keep the valuation and replace one-step accessibility by reachability. -/
@[expose] def reachabilityModel : KripkeModel W Atom :=
  ⟨M.nonempty_world, Relation.ReflTransGen M.rel, M.valuation⟩

/-- The quotient model for a valuation constant on mutually reachable worlds. -/
@[expose] def condensationModel
    (agrees : ∀ ⦃x y⦄, Relation.ReflTransGen M.rel x y → Relation.ReflTransGen M.rel y x →
      ∀ a, M.valuation x a ↔ M.valuation y a) : KripkeModel M.ReachabilityClass Atom where
  nonempty_world := by
    obtain ⟨x⟩ := M.nonempty_world
    exact ⟨M.reachabilityClass x⟩
  rel := M.condensationRel
  valuation c a := Quotient.liftOn c (fun x ↦ M.valuation x a) (by
    intro x y h
    change Relation.ReflTransGen M.rel x y ∧ Relation.ReflTransGen M.rel y x at h
    exact propext (agrees h.1 h.2 a))

/-- A quotient edge lifts to a reachable representative from the specified starting world. -/
@[expose] def condensationProjection
    (agrees : ∀ ⦃x y⦄, Relation.ReflTransGen M.rel x y → Relation.ReflTransGen M.rel y x →
      ∀ a, M.valuation x a ↔ M.valuation y a) :
    BoundedMorphism M.reachabilityModel (M.condensationModel agrees) where
  toFun := M.reachabilityClass
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun {x y} h ↦ (M.condensationRel_class_iff x y).mpr h
  back := by
    intro x d
    refine Quotient.inductionOn d ?_
    intro y h
    exact ⟨y, (M.condensationRel_class_iff x y).mp h, rfl⟩

/-- Every class is the image of a world under the bounded projection. -/
theorem condensationProjection_surjective
    (agrees : ∀ ⦃x y⦄, Relation.ReflTransGen M.rel x y → Relation.ReflTransGen M.rel y x →
      ∀ a, M.valuation x a ↔ M.valuation y a) :
    Function.Surjective (M.condensationProjection agrees) := by
  intro c
  exact Quotient.inductionOn c fun x ↦ ⟨x, rfl⟩

end Cslib.Modal.KripkeModel
