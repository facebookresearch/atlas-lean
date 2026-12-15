/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Countable towers of bounded Kripke morphisms

A thread chooses a world at every level, compatibly with the bonding maps.
For surjective bonding maps, any prescribed world extends to a thread. The
same construction on the successor sets of a given thread lifts a prescribed
edge at any level. Thus each coordinate projection is a surjective bounded
morphism. No categorical universal property is asserted.
-/

public section

namespace Cslib.Modal

universe u v

/-- A sequence of Kripke models with bounded maps from each level to the preceding one. -/
structure BoundedMorphismTower (Atom : Type v) where
  World : Nat → Type u
  model : (n : Nat) → KripkeModel (World n) Atom
  bonding : (n : Nat) → BoundedMorphism (model (n + 1)) (model n)

namespace BoundedMorphismTower

variable {Atom : Type v} (T : BoundedMorphismTower.{u, v} Atom)

/-- A compatible choice of one world at every level. -/
structure Thread where
  atLevel : (n : Nat) → T.World n
  compatible : ∀ n, T.bonding n (atLevel (n + 1)) = atLevel n

private theorem existsCoherentAt {V : Nat → Type u} (down : (n : Nat) → V (n + 1) → V n)
    (onto : ∀ n, Function.Surjective (down n)) (k : Nat) (a : V k) :
    ∃ s : (n : Nat) → V n, (∀ n, down n (s (n + 1)) = s n) ∧ s k = a := by
  induction k generalizing V with
  | zero =>
    let choosePre (n : Nat) (b : V n) : V (n + 1) := Classical.choose (onto n b)
    let s : (n : Nat) → V n := Nat.rec (motive := V) a choosePre
    refine ⟨s, ?_, rfl⟩
    intro n
    exact Classical.choose_spec (onto n (s n))
  | succ k ih =>
    obtain ⟨s, coherent, fixed⟩ := ih (V := fun n ↦ V (n + 1))
      (fun n ↦ down (n + 1)) (fun n ↦ onto (n + 1)) a
    let prepend : (n : Nat) → V n
      | 0 => down 0 (s 0)
      | n + 1 => s n
    refine ⟨prepend, ?_, fixed⟩
    intro n
    cases n with
    | zero => rfl
    | succ n => exact coherent n

/-- Any world at any level belongs to a thread when every bonding map is surjective. -/
theorem exists_thread_at (onto : ∀ n, Function.Surjective (T.bonding n))
    (k : Nat) (world : T.World k) : ∃ x : T.Thread, x.atLevel k = world := by
  obtain ⟨s, coherent, fixed⟩ := existsCoherentAt (fun n ↦ T.bonding n) onto k world
  exact ⟨⟨s, coherent⟩, fixed⟩

/-- By compatibility, all coordinates of a thread agree on every atom. -/
theorem thread_atom_iff (x : T.Thread) (n : Nat) (atom : Atom) :
    (T.model 0).valuation (x.atLevel 0) atom ↔ (T.model n).valuation (x.atLevel n) atom := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    apply ih.trans
    have step := (T.bonding n).atom_iff (x.atLevel (n + 1)) atom
    rw [x.compatible n] at step
    exact step.symm

/-- The model on threads has coordinatewise edges and takes its atoms at level zero. -/
def threadModel (onto : ∀ n, Function.Surjective (T.bonding n)) : KripkeModel T.Thread Atom where
  nonempty_world := by
    obtain ⟨world⟩ := (T.model 0).nonempty_world
    obtain ⟨x, _⟩ := T.exists_thread_at onto 0 world
    exact ⟨x⟩
  rel x y := ∀ n, (T.model n).rel (x.atLevel n) (y.atLevel n)
  valuation x := (T.model 0).valuation (x.atLevel 0)

/-- Accessibility of threads is precisely accessibility at every level. -/
theorem threadModel_rel_iff (onto : ∀ n, Function.Surjective (T.bonding n)) (x y : T.Thread) :
    (T.threadModel onto).rel x y ↔ ∀ n, (T.model n).rel (x.atLevel n) (y.atLevel n) := by
  constructor <;> exact fun h ↦ h

/-- Evaluation at any level is bounded. To lift an edge, build a thread in
its source thread's successor sets, using `back` for the bonding maps there. -/
def projection (onto : ∀ n, Function.Surjective (T.bonding n)) (k : Nat) :
    BoundedMorphism (T.threadModel onto) (T.model k) where
  toFun x := x.atLevel k
  atom_iff x atom := T.thread_atom_iff x k atom
  forth := fun edge ↦ edge k
  back := by
    intro x world edge
    let Succ (n : Nat) := {y : T.World n // (T.model n).rel (x.atLevel n) y}
    let down (n : Nat) (y : Succ (n + 1)) : Succ n :=
      ⟨T.bonding n y.val, by
        have h := (T.bonding n).forth y.property
        rw [x.compatible n] at h
        exact h⟩
    have ontoSucc (n : Nat) : Function.Surjective (down n) := by
      intro y
      have h : (T.model n).rel (T.bonding n (x.atLevel (n + 1))) y.val := by
        rw [x.compatible n]
        exact y.property
      obtain ⟨z, hz, image⟩ := (T.bonding n).back h
      exact ⟨⟨z, hz⟩, Subtype.ext image⟩
    obtain ⟨ys, coherent, fixed⟩ := existsCoherentAt down ontoSucc k ⟨world, edge⟩
    exact ⟨⟨fun n ↦ (ys n).val, fun n ↦ congrArg Subtype.val (coherent n)⟩,
      fun n ↦ (ys n).property, congrArg Subtype.val fixed⟩

@[simp] theorem projection_apply (onto : ∀ n, Function.Surjective (T.bonding n))
    (k : Nat) (x : T.Thread) : T.projection onto k x = x.atLevel k := by
  exact Eq.refl _

/-- Every coordinate projection is surjective on worlds. -/
theorem projection_surjective (onto : ∀ n, Function.Surjective (T.bonding n)) (k : Nat) :
    Function.Surjective (T.projection onto k) :=
  fun world ↦ T.exists_thread_at onto k world

/-- Projecting one level higher and applying the bonding map is the same projection. -/
theorem bonding_comp_projection (onto : ∀ n, Function.Surjective (T.bonding n)) (k : Nat) :
    (T.bonding k).comp (T.projection onto (k + 1)) = T.projection onto k :=
  BoundedMorphism.ext _ _ fun x ↦ x.compatible k

end BoundedMorphismTower

end Cslib.Modal
