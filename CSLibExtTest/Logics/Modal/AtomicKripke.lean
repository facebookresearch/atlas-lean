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
  states := {x | x = 0}
  rel x y := x = 0 ∧ y = 0 ∧ loop = true
  label x p := x = 0 ∧ p = 0
  rel_states := fun h => ⟨h.1, h.2.1⟩
  label_state := fun h => h.1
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

example : ((singletonModel true).toKripkeModel hasState).Satisfies root (.atom 0) :=
  ((singletonModel true).toKripkeModel_atom hasState root 0).mpr ⟨rfl, rfl⟩

example : ¬((singletonModel true).toKripkeModel hasState).Satisfies root (.atom 1) := by
  intro h
  exact (by decide : (1 : ℕ) ≠ 0)
    (((singletonModel true).toKripkeModel_atom hasState root 1).mp h).2

local instance : MulAction Symmetry Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def branching : KripkeModel Bool Bool where
  nonempty_world := ⟨false⟩
  rel x y := x = false ∨ y = true
  valuation x p := x = p

private def lifted : AtomicKripkeModel Symmetry ℕ Bool Bool :=
  AtomicKripkeModel.ofClassical branching (fun _ _ => rfl) (fun _ _ => rfl)

private theorem ff : lifted.rel false false :=
  (AtomicKripkeModel.ofClassical_rel (A := ℕ) branching (fun _ _ => rfl) (fun _ _ => rfl) _ _).mpr
    (Or.inl rfl)

private theorem ft : lifted.rel false true :=
  (AtomicKripkeModel.ofClassical_rel (A := ℕ) branching (fun _ _ => rfl) (fun _ _ => rfl) _ _).mpr
    (Or.inl rfl)

-- Both worlds are reachable from false, so existence alone is not determinism.
example : ¬lifted.IsDeterministic := by
  intro h
  obtain ⟨y, _, hu⟩ := h false (lifted.rel_states ff).1
  have hf : false = y := hu false ⟨(lifted.rel_states ff).2, ff⟩
  have ht : true = y := hu true ⟨(lifted.rel_states ft).2, ft⟩
  cases hf.trans ht.symm

example : ¬lifted.rel true false := by
  intro h
  have hf := (AtomicKripkeModel.ofClassical_rel (A := ℕ) branching (fun _ _ => rfl)
    (fun _ _ => rfl) true false).mp h
  exact hf.elim Bool.noConfusion Bool.noConfusion

example : lifted.label true true ∧ ¬lifted.label true false := by
  exact ⟨(AtomicKripkeModel.ofClassical_label (A := ℕ) branching (fun _ _ => rfl)
    (fun _ _ => rfl) true true).mpr rfl,
    fun h => Bool.noConfusion ((AtomicKripkeModel.ofClassical_label (A := ℕ) branching
      (fun _ _ => rfl) (fun _ _ => rfl) true false).mp h)⟩

end Cslib.Modal.Atomic.Tests
