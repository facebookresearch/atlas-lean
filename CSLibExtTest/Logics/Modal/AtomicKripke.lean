/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.AtomicKripke
meta import Mathlib.Tactic.Linter.Style -- shake: keep

namespace Cslib.Modal.Atomic.Tests

open scoped Pointwise

private abbrev Symmetry := equalitySymmetry ℕ
private abbrev Stabilizer (s : Finset ℕ) := fixingSubgroup Symmetry (s : Set ℕ)

private def swapFromZero (x : ℕ) : Symmetry := ⟨Equiv.swap 0 x, Subgroup.mem_top _⟩

private theorem swapFromZero_apply (x : ℕ) : swapFromZero x • (0 : ℕ) = x :=
  Equiv.swap_apply_left _ _

private def emptyStabilizer (g : Symmetry) : Stabilizer ∅ :=
  ⟨g, (mem_fixingSubgroup_iff Symmetry).mpr fun _ h => False.elim (Finset.notMem_empty _ h)⟩

-- The exchange of 0 and 1 is an equality automorphism but not an order automorphism.
example : ¬(swapFromZero 1).val ∈ orderedSymmetry ℕ := by
  intro h
  have hlt := (mem_orderedSymmetry.mp h 0 1).mpr (by decide)
  change Equiv.swap (0 : ℕ) 1 0 < Equiv.swap 0 1 1 at hlt
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
  exact (by decide : ¬(1 : ℕ) < 0) hlt

private def translateTwo : Equiv.Perm ℤ where
  toFun n := n + 2
  invFun n := n - 2
  left_inv n := by
    change n + 2 - 2 = n
    omega
  right_inv n := by
    change n - 2 + 2 = n
    omega

-- Ordered symmetries need not be trivial: translating the integers preserves strict order.
example : translateTwo ∈ orderedSymmetry ℤ := by
  apply mem_orderedSymmetry.mpr
  intro a b
  change a + 2 < b + 2 ↔ a < b
  omega

example : ¬MulAction.Supports Symmetry (∅ : Set ℕ) (0 : ℕ) := by
  intro hs
  have h := hs (swapFromZero 1) (fun {_} ha => False.elim ha)
  rw [swapFromZero_apply] at h
  exact (by decide : (1 : ℕ) ≠ 0) h

-- Setwise preservation of {0,1} permits the swap, but pointwise support fixes 0.
example : MulAction.Supports Symmetry (({0, 1} : Finset ℕ) : Set ℕ) (0 : ℕ) :=
  MulAction.supports_of_mem Symmetry (by simp)

private theorem zero_iff (g : Stabilizer {0}) (x : ℕ) : g • x = (0 : ℕ) ↔ x = 0 := by
  have h0 := (mem_fixingSubgroup_iff Symmetry).mp g.property 0 (Finset.mem_singleton_self 0)
  change g.val.val x = 0 ↔ x = 0
  exact ⟨fun h => g.val.val.injective (h.trans h0.symm), fun h => h.symm ▸ h0⟩

-- The state 0 can carry a self-loop, or be a deadlock, with the same labels and support.
private def singletonModel (loop : Bool) : AtomicKripkeModel Symmetry ℕ ℕ where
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

-- The whole group moves this state set, even though a finite support fixes it.
example : ¬MulAction.Supports Symmetry ((∅ : Finset ℕ) : Set ℕ) (singletonModel true).states := by
  intro h
  have hx : (0 : ℕ) ∈ (singletonModel true).states := rfl
  have hkeep := (set_support_iff (G := Symmetry) (S := ∅)).mp h
  have hmem := (hkeep (emptyStabilizer (swapFromZero 1)) 0).mpr hx
  change swapFromZero 1 • (0 : ℕ) = 0 at hmem
  rw [swapFromZero_apply] at hmem
  exact (by decide : (1 : ℕ) ≠ 0) hmem

-- The same permutation must act on both argument positions of equality.
example : SupportsRelation (G := Symmetry) ∅ (fun x y : ℕ => x = y) := by
  apply supportsRelation_iff.mpr
  intro g x y
  exact g.val.val.injective.eq_iff

example : (singletonModel true).IsDeterministic := by
  apply AtomicKripkeModel.isDeterministic_iff.mpr
  intro x hx
  exact ⟨0, ⟨rfl, hx, rfl, rfl⟩, fun _ hy => hy.1⟩

example : ¬(singletonModel false).IsDeterministic := by
  intro h
  obtain ⟨_, hy, _⟩ := AtomicKripkeModel.isDeterministic_iff.mp h 0 rfl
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

-- Infinitely many atoms have a one-representative orbit cover, under the empty support.
example : OrbitFinite (G := Symmetry) (Set.univ : Set ℕ) := by
  apply orbitFinite_iff.mpr
  refine ⟨∅, set_support_iff.mpr (fun _ _ => Iff.rfl),
    {0}, Set.finite_singleton 0, Set.subset_univ _, ?_⟩
  intro x _
  exact ⟨0, Set.mem_singleton 0,
    MulAction.mem_orbit_iff.mpr ⟨emptyStabilizer (swapFromZero x), swapFromZero_apply x⟩⟩

-- The even-number set has no finite support: outside a proposed support, swap opposite parities.
example : ¬OrbitFinite (G := Symmetry) {x : ℕ | x % 2 = 0} := by
  intro h
  obtain ⟨s, hs, _, _, _, _⟩ := orbitFinite_iff.mp h
  let e := 2 * (s.sup id + 1)
  let o := e + 1
  let σ : Symmetry := ⟨Equiv.swap e o, Subgroup.mem_top _⟩
  have hfix : σ ∈ Stabilizer s := by
    apply (mem_fixingSubgroup_iff Symmetry).mpr
    intro a ha
    have hle : a ≤ s.sup id := Finset.le_sup (f := id) ha
    change Equiv.swap e o a = a
    exact Equiv.swap_apply_of_ne_of_ne (by dsimp [e]; omega) (by dsimp [o, e]; omega)
  have hm := ((set_support_iff.mp hs ⟨σ, hfix⟩ e).mpr (by dsimp [e]; omega))
  change Equiv.swap e o e % 2 = 0 at hm
  rw [Equiv.swap_apply_left] at hm
  dsimp [o, e] at hm
  omega

local instance : MulAction Symmetry Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def branching : KripkeModel Bool Bool where
  nonempty_world := ⟨false⟩
  rel x y := x = false ∨ y = true
  valuation x p := x = p

private def lifted : AtomicKripkeModel Symmetry Bool Bool :=
  AtomicKripkeModel.ofClassical branching (fun _ _ => rfl) (fun _ _ => rfl)

private theorem ff : lifted.rel false false :=
  (AtomicKripkeModel.ofClassical_rel branching (fun _ _ => rfl) (fun _ _ => rfl) _ _).mpr
    (Or.inl rfl)

private theorem ft : lifted.rel false true :=
  (AtomicKripkeModel.ofClassical_rel branching (fun _ _ => rfl) (fun _ _ => rfl) _ _).mpr
    (Or.inl rfl)

-- Both worlds are reachable from false, so existence of successors is not determinism.
example : ¬lifted.IsDeterministic := by
  intro h
  obtain ⟨y, _, hu⟩ := AtomicKripkeModel.isDeterministic_iff.mp h false (lifted.rel_states ff).1
  have hf : false = y := hu false ⟨(lifted.rel_states ff).2, ff⟩
  have ht : true = y := hu true ⟨(lifted.rel_states ft).2, ft⟩
  cases hf.trans ht.symm

example : ¬lifted.rel true false := by
  intro h
  have hf := (AtomicKripkeModel.ofClassical_rel branching (fun _ _ => rfl)
    (fun _ _ => rfl) true false).mp h
  exact hf.elim Bool.noConfusion Bool.noConfusion

example : lifted.label true true ∧ ¬lifted.label true false := by
  exact ⟨(AtomicKripkeModel.ofClassical_label branching (fun _ _ => rfl)
    (fun _ _ => rfl) true true).mpr rfl,
    fun h => Bool.noConfusion ((AtomicKripkeModel.ofClassical_label branching (fun _ _ => rfl)
      (fun _ _ => rfl) true false).mp h)⟩

end Cslib.Modal.Atomic.Tests
