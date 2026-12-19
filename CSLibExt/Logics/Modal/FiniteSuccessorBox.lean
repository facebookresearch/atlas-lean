/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.FixedPoints

/-!
# Finite evidence for the Kripke box

At a world with finitely many immediate successors, truth of a set-valued
box only needs a finite subset of the set. Conversely the finite-evidence
property implies finiteness of the successor set. Finite evidence puts the
entire box into one stage of a nonempty directed union. In an image-finite
model, adjoining a fixed goal set preserves this property, so the resulting
least fixed point is the union of the finite iterates from the empty set.
-/

public section

namespace Cslib.Modal.KripkeModel

variable {W Atom ι : Type*} (M : KripkeModel W Atom)

/-- The worlds all of whose immediate successors lie in `s`. -/
@[expose] def successorBox (s : Set W) : Set W := {x | ∀ y, M.rel x y → y ∈ s}

/-- Enlarging the target set enlarges the box. -/
theorem successorBox_monotone : Monotone M.successorBox :=
  fun _ _ sub _ hx y edge ↦ sub (hx y edge)

/-- A world's box admits finite evidence on every set exactly when it has
finitely many immediate successors. A witness contains all successors, not
just one of them. -/
theorem box_finite_evidence_iff (x : W) :
    ({y | M.rel x y} : Set W).Finite ↔
      ∀ s : Set W, x ∈ M.successorBox s →
        ∃ t : Finset W, (t : Set W) ⊆ s ∧ x ∈ M.successorBox (t : Set W) := by
  constructor
  · intro finite s hx
    refine ⟨finite.toFinset, ?_, ?_⟩
    · intro y hy
      exact hx y (finite.mem_toFinset.mp hy)
    · intro y edge
      exact finite.mem_toFinset.mpr edge
  · intro evidence
    obtain ⟨t, _, h⟩ := evidence Set.univ (fun _ _ ↦ Set.mem_univ _)
    exact t.finite_toSet.subset (fun y edge ↦ h y edge)

private theorem finset_subset_some_stage [Nonempty ι] (s : ι → Set W)
    (directed : Directed (· ⊆ ·) s) (t : Finset W) (sub : (t : Set W) ⊆ ⋃ i, s i) :
    ∃ i, (t : Set W) ⊆ s i := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, by simp⟩
  | @insert y t _ ih =>
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (sub (Finset.mem_insert_self y t))
    obtain ⟨j, hj⟩ := ih (fun _ h ↦ sub (Finset.mem_insert.mpr (Or.inr h)))
    obtain ⟨k, hik, hjk⟩ := directed i j
    refine ⟨k, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hik hi
    · exact hjk (hj h)

/-- At a world with finitely many successors, a box over a nonempty directed
union holds exactly when it holds at one stage. Nonemptiness also covers the
case of a world with no successors. -/
theorem mem_successorBox_iUnion_iff [Nonempty ι] (s : ι → Set W)
    (directed : Directed (· ⊆ ·) s) (x : W) (finite : ({y | M.rel x y} : Set W).Finite) :
    x ∈ M.successorBox (⋃ i, s i) ↔ ∃ i, x ∈ M.successorBox (s i) := by
  constructor
  · intro hx
    obtain ⟨t, sub, evidence⟩ := (M.box_finite_evidence_iff x).mp finite _ hx
    obtain ⟨i, included⟩ := finset_subset_some_stage s directed t sub
    exact ⟨i, M.successorBox_monotone included evidence⟩
  · rintro ⟨i, hx⟩
    exact M.successorBox_monotone (fun _ h ↦ Set.mem_iUnion.mpr ⟨i, h⟩) hx

/-- The operator that admits goal worlds and worlds whose successors are already admitted. -/
@[expose] def goalBoxStep (goal : Set W) : Set W →o Set W where
  toFun s := goal ∪ M.successorBox s
  monotone' := fun _ _ sub _ hx ↦ hx.elim Or.inl (fun h ↦ Or.inr (M.successorBox_monotone sub h))

/-- Finite-stage approximation for the least fixed point of `goal ∪ box`.
The carrier can be infinite; only each immediate successor set must be finite. -/
theorem goalBoxStep_lfp_eq_iUnion_iterate (goal : Set W)
    (finite : ∀ x, ({y | M.rel x y} : Set W).Finite) :
    (M.goalBoxStep goal).lfp = ⋃ n : ℕ, (M.goalBoxStep goal : Set W → Set W)^[n] ∅ := by
  let step := M.goalBoxStep goal
  let approx (n : ℕ) := (step : Set W → Set W)^[n] ∅
  change step.lfp = ⋃ n, approx n
  have next (n : ℕ) : approx (n + 1) = step (approx n) :=
    Function.iterate_succ_apply' (step : Set W → Set W) n ∅
  have adjacent (n : ℕ) : approx n ⊆ approx (n + 1) := by
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      calc
        approx (n + 1) = step (approx n) := next n
        _ ≤ step (approx (n + 1)) := step.monotone ih
        _ = approx (n + 1 + 1) := (next (n + 1)).symm
  have increasing := monotone_nat_of_le_succ (f := approx) adjacent
  have directed : Directed (· ⊆ ·) approx :=
    fun i j ↦ ⟨max i j, increasing (le_max_left i j), increasing (le_max_right i j)⟩
  apply le_antisymm
  · apply step.lfp_le
    intro x hx
    change x ∈ goal ∪ M.successorBox (⋃ n, approx n) at hx
    rcases hx with hx | hx
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      rw [next 0]
      exact Or.inl hx
    · obtain ⟨n, hn⟩ := (M.mem_successorBox_iUnion_iff approx directed x (finite x)).mp hx
      refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [next n]
      exact Or.inr hn
  · have bound (n : ℕ) : approx n ⊆ step.lfp := by
      induction n with
      | zero => exact Set.empty_subset _
      | succ n ih =>
        rw [next n, ← step.map_lfp]
        exact step.monotone ih
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact bound n hn

end Cslib.Modal.KripkeModel
