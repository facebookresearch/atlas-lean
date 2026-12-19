/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Fin.Basic

/-!
# Unique lifts of infinite Kripke paths

A bounded morphism already lifts each successor. If it is injective on each world's
successors, the one-step lift is unique. Iterating from a specified source world lifts a
whole infinite target path, and induction proves uniqueness at every index. The map need
not be globally injective or surjective.
-/

@[expose] public section

namespace Cslib.Modal

variable {A W V : Type*} {M : KripkeModel W A} {N : KripkeModel V A}

/-- A sequence follows an edge at each step, without any distinctness requirement. -/
def KripkeModel.IsInfinitePath (M : KripkeModel W A) (p : ℕ → W) : Prop :=
  ∀ n, M.rel (p n) (p (n + 1))

namespace BoundedMorphism

/-- A morphism distinguishes any two successors of the same source world. -/
def SuccessorInjective (f : BoundedMorphism M N) : Prop :=
  ∀ ⦃x y z : W⦄, M.rel x y → M.rel x z → f y = f z → y = z

/-- Local injectivity is equivalent to unique one-step lifting from each source world. -/
theorem successorInjective_iff_existsUnique_back (f : BoundedMorphism M N) :
    f.SuccessorInjective ↔ ∀ x v, N.rel (f x) v → ∃! y, M.rel x y ∧ f y = v := by
  constructor
  · intro inj x v hv
    obtain ⟨y, hy, hfy⟩ := f.back hv
    exact ⟨y, ⟨hy, hfy⟩, fun z hz => inj hz.1 hy (hz.2.trans hfy.symm)⟩
  · intro back x y z hy hz he
    exact (back x (f y) (f.forth hy)).unique ⟨hy, rfl⟩ ⟨hz, he.symm⟩

/-- Two paths from the same source world that have equal images at every index coincide. -/
theorem eq_of_infinitePath_image_eq (f : BoundedMorphism M N) (inj : f.SuccessorInjective)
    {p q : ℕ → W} (hp : M.IsInfinitePath p) (hq : M.IsInfinitePath q)
    (start : p 0 = q 0) (image : ∀ n, f (p n) = f (q n)) : p = q := by
  funext n
  induction n with
  | zero => exact start
  | succ n ih => exact inj (hp n) (ih.symm ▸ hq n) (image (n + 1))

/-- An infinite target path lifts uniquely from any prescribed source world over its start.
The lifted path has the given image at every index. -/
theorem existsUnique_infinitePath_lift (f : BoundedMorphism M N) (inj : f.SuccessorInjective)
    (q : ℕ → V) (hq : N.IsInfinitePath q) (x : W) (start : f x = q 0) :
    ∃! p : ℕ → W, p 0 = x ∧ M.IsInfinitePath p ∧ ∀ n, f (p n) = q n := by
  have next (n : ℕ) (y : {w : W // f w = q n}) :
      ∃ z, M.rel y.val z ∧ f z = q (n + 1) := by
    apply f.back
    rw [y.property]
    exact hq n
  let step (n : ℕ) (y : {w : W // f w = q n}) : {w : W // f w = q (n + 1)} :=
    ⟨(next n y).choose, (next n y).choose_spec.2⟩
  let lift (n : ℕ) : {w : W // f w = q n} :=
    Nat.rec (motive := fun n => {w : W // f w = q n}) ⟨x, start⟩ step n
  have valid : M.IsInfinitePath (fun n => (lift n).val) := by
    intro n
    exact (next n (lift n)).choose_spec.1
  refine ⟨fun n => (lift n).val, ⟨rfl, valid, fun n => (lift n).property⟩, ?_⟩
  rintro p ⟨hp, hpath, himage⟩
  exact f.eq_of_infinitePath_image_eq inj hpath valid hp
    (fun n => (himage n).trans (lift n).property.symm)

end BoundedMorphism

end Cslib.Modal
