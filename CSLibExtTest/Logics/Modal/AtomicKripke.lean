/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.AtomicKripke
import Mathlib.Algebra.Group.Action.End

namespace Cslib.Modal.Atomic.Tests

open Cslib.Nominal
open scoped Pointwise

private abbrev Symmetry := Equiv.Perm ℕ
private abbrev Stabilizer (s : Finset ℕ) := fixingSubgroup Symmetry (s : Set ℕ)

private theorem zero_iff (g : Stabilizer {0}) (x : ℕ) : g • x = (0 : ℕ) ↔ x = 0 := by
  have h0 := (mem_fixingSubgroup_iff Symmetry).mp g.property 0 (Finset.mem_singleton_self 0)
  change g.val x = 0 ↔ x = 0
  exact ⟨fun h => g.val.injective (h.trans h0.symm), fun h => h.symm ▸ h0⟩

-- The state 0 can carry a self-loop or be a deadlock, with the same labels and support.
private def singletonModel (loop : Bool) : AtomicKripkeModel Symmetry ℕ ℕ ℕ where
  nonempty_world := ⟨0⟩
  states := {x | x = 0}
  rel x y := x = 0 ∧ y = 0 ∧ loop = true
  valuation x p := x = 0 ∧ p = 0
  rel_states := fun h => ⟨h.1, h.2.1⟩
  valuation_state := fun h => h.1
  state_finite_support := fun x _ =>
    ⟨{x}, MulAction.supports_of_mem Symmetry (Finset.mem_singleton_self x)⟩
  proposition_finite_support := fun p =>
    ⟨{p}, MulAction.supports_of_mem Symmetry (Finset.mem_singleton_self p)⟩
  supported :=
    ⟨{0}, set_support_iff.mpr zero_iff,
      supportsRelation_iff.mpr fun g x y => (zero_iff g x).and ((zero_iff g y).and Iff.rfl),
      supportsRelation_iff.mpr fun g x p => (zero_iff g x).and (zero_iff g p)⟩

-- The whole group moves this state set, though a finite support fixes it.
example : ¬MulAction.Supports Symmetry ((∅ : Finset ℕ) : Set ℕ) (singletonModel true).states := by
  intro h
  let g : Symmetry := Equiv.swap 0 1
  let g' : Stabilizer ∅ := ⟨g, (mem_fixingSubgroup_iff Symmetry).mpr fun _ h' => by simp at h'⟩
  have hx : (0 : ℕ) ∈ (singletonModel true).states := rfl
  have hkeep := (set_support_iff (G := Symmetry) (S := (∅ : Finset ℕ))).mp h
  have hmem := (hkeep g' 0).mpr hx
  change Equiv.swap (0 : ℕ) 1 0 = 0 at hmem
  rw [Equiv.swap_apply_left] at hmem
  exact (by decide : (1 : ℕ) ≠ 0) hmem

example : (singletonModel true).IsDeterministic := by
  intro x hx
  exact ⟨0, ⟨rfl, hx, rfl, rfl⟩, fun _ hy => hy.1⟩

example : ¬(singletonModel false).IsDeterministic := by
  intro h
  obtain ⟨_, hy, _⟩ := h 0 rfl
  have hf : false = true := hy.2.2.2
  cases hf

private theorem hasState : (singletonModel true).states.Nonempty := ⟨0, rfl⟩
private def root : (singletonModel true).states := ⟨0, rfl⟩

example : ((singletonModel true).restrict hasState).Satisfies root (.atom 0) :=
  ((singletonModel true).restrict_atom hasState root 0).mpr ⟨rfl, rfl⟩

example : ¬((singletonModel true).restrict hasState).Satisfies root (.atom 1) := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0)
    (((singletonModel true).restrict_atom hasState root 1).mp h).2

example : ((singletonModel true).restrict hasState).rel root root :=
  ((singletonModel true).restrict_rel hasState root root).mpr ⟨rfl, rfl, rfl⟩

-- The ambient Kripke type is nonempty, but it need not contribute any actual states.
private def emptyModel : AtomicKripkeModel Symmetry ℕ ℕ ℕ where
  nonempty_world := ⟨0⟩
  states := ∅
  rel _ _ := False
  valuation _ _ := False
  rel_states h := h.elim
  valuation_state h := h.elim
  state_finite_support _ h := h.elim
  proposition_finite_support p := ⟨{p}, MulAction.supports_of_mem Symmetry (by simp)⟩
  supported := ⟨∅, set_support_iff.mpr (fun _ _ => Iff.rfl),
    supportsRelation_iff.mpr (fun _ _ _ => Iff.rfl),
    supportsRelation_iff.mpr (fun _ _ _ => Iff.rfl)⟩

example : ¬ emptyModel.states.Nonempty := by
  rintro ⟨_, h⟩
  exact h

example : emptyModel.IsOrbitFinite := by
  change OrbitFinite Symmetry ℕ (∅ : Set ℕ)
  exact orbitFinite_of_finite (S := ∅) (set_support_iff.mpr (fun _ _ => Iff.rfl)) Set.finite_empty

local instance : MulAction Symmetry Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def branching : KripkeModel Bool Bool where
  nonempty_world := ⟨false⟩
  rel x y := x = false ∨ y = true
  valuation x p := x = p

private theorem trivialBool (g : Symmetry) (b : Bool) : g • b = b := rfl

private def lifted : AtomicKripkeModel Symmetry ℕ Bool Bool :=
  AtomicKripkeModel.ofClassical ℕ branching trivialBool trivialBool

private theorem lifted_base : lifted.toKripkeModel = branching :=
  AtomicKripkeModel.ofClassical_toKripkeModel ℕ branching trivialBool trivialBool

example : lifted.states = Set.univ :=
  AtomicKripkeModel.ofClassical_states ℕ branching trivialBool trivialBool

example : lifted.IsOrbitFinite :=
  (AtomicKripkeModel.ofClassical_orbitFinite_iff ℕ branching trivialBool trivialBool).mpr
    inferInstance

example (K : Set Bool) : OrbitFinite Symmetry ℕ K ↔ K.Finite :=
  orbitFinite_iff_finite_of_trivial trivialBool

private theorem ff : lifted.toKripkeModel.rel false false := by
  rw [lifted_base]
  exact Or.inl rfl

private theorem ft : lifted.toKripkeModel.rel false true := by
  rw [lifted_base]
  exact Or.inl rfl

-- Both worlds are reachable from false, so existence alone is not determinism.
example : ¬lifted.IsDeterministic := by
  intro h
  obtain ⟨y, _, hu⟩ := h false (lifted.rel_states ff).1
  have hf : false = y := hu false ⟨(lifted.rel_states ff).2, ff⟩
  have ht : true = y := hu true ⟨(lifted.rel_states ft).2, ft⟩
  cases hf.trans ht.symm

example : ¬lifted.toKripkeModel.rel true false := by
  rw [lifted_base]
  intro h
  exact h.elim Bool.noConfusion Bool.noConfusion

example : lifted.toKripkeModel.valuation true true ∧
    ¬lifted.toKripkeModel.valuation true false := by
  rw [lifted_base]
  exact ⟨rfl, Bool.noConfusion⟩

end Cslib.Modal.Atomic.Tests
