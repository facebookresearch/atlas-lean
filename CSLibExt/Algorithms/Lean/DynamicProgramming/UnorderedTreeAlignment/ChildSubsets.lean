/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.UnorderedTreeAlignment.Model
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Counting child-subset trials for unordered tree alignment

For an ordered pair of nodes let `C,D` be their child sets. A table key is a subset of each.
To split the left subset, choose an inner subset of it and try a child on the right; a split
on the right exchanges their roles. The trial space below includes failed membership tests:
the distinguished opposite child need not belong to its current subset. These are bounds on
indices inspected, not a claim that a recurrence computes a maximum at unit cost.

Source: the child-subset counting argument of Hufsky et al., *Fast alignment of fragmentation
trees* (2012), §3, Lemma 1, <https://doi.org/10.1093/bioinformatics/bts207>.
-/

@[expose] public section

open scoped BigOperators

namespace UnorderedTreeAlignment

/-- Inner and outer subsets of a finite child type, in that order. -/
abbrev Nested (C : Type*) := {p : Finset C × Finset C // p.1 ⊆ p.2}

-- A child is outside both subsets, in the outer subset only, or in both.
private noncomputable def nestedEquiv (C : Type*) [Fintype C] : Nested C ≃ (C → Option Bool) := by
  classical
  refine
    { toFun := fun p x ↦ if x ∈ p.val.1 then some true else
          if x ∈ p.val.2 then some false else none
      invFun := fun f ↦ ⟨(Finset.univ.filter fun x ↦ f x = some true,
          Finset.univ.filter fun x ↦ f x ≠ none), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx']; decide⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · ext x
      by_cases hi : x ∈ p.val.1
      · simp [hi]
      · by_cases x ∈ p.val.2 <;> simp_all
    · ext x
      by_cases hi : x ∈ p.val.1
      · have ho := p.property hi
        simp [hi, ho]
      · by_cases ho : x ∈ p.val.2 <;> simp [hi, ho]
  · intro f
    funext x
    cases h : f x with
    | none => simp [h]
    | some z => cases z <;> simp [h]

/-- A child set of size `d` has exactly `3^d` pairs of nested subsets. -/
theorem card_nested (C : Type*) [Fintype C] [DecidableEq C] :
    Fintype.card (Nested C) = 3 ^ Fintype.card C := by
  calc
    _ = Fintype.card (C → Option Bool) := Fintype.card_congr (nestedEquiv C)
    _ = _ := by simp

/-- For child sets `C` and `D` of sizes `a` and `b`, there are `2^a · 2^b` table cells (pairs of
subsets), including the empty/empty cell. -/
theorem card_cells (C D : Type*) [Fintype C] [Fintype D] :
    Fintype.card (Finset C × Finset D) = 2 ^ Fintype.card C * 2 ^ Fintype.card D := by
  simp

/-- The split trials at a pair of child sets `C` and `D`: either nested subsets of `C`, a subset
of `D` and a distinguished child of `D`, or the same with the roles of `C` and `D` exchanged.
The distinguished child need not belong to the chosen subset. -/
abbrev SplitTrial (C D : Type*) := (Nested C × Finset D × D) ⊕ (Finset C × Nested D × C)

/-- The trial count for child sets of sizes `a` and `b`:
`branches a b = 3^a · 2^b · b + 2^a · 3^b · a`. -/
def branches (a b : ℕ) : ℕ := 3 ^ a * 2 ^ b * b + 2 ^ a * 3 ^ b * a

/-- The number of split trials at child sets of sizes `a` and `b` is `branches a b`, before
rejecting invalid choices. -/
theorem card_splitTrial (C D : Type*) [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D] :
    Fintype.card (SplitTrial C D) = branches (Fintype.card C) (Fintype.card D) := by
  simp [SplitTrial, branches, Fintype.card_prod, Fintype.card_sum, card_nested, Nat.mul_assoc]

-- Moving a unit of excess degree from the ternary to the binary exponent pays for its
-- contribution to the linear factor. The slack of two is needed at the start of induction.
private theorem absorb (b k : ℕ) :
    (max b 2 + k) * 2 ^ k ≤ max b 2 * 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : 2 ≤ max b 2 := le_max_right _ _
    calc
      _ = ((max b 2 + k) * 2 + 2) * 2 ^ k := by rw [pow_succ]; ring
      _ ≤ ((max b 2 + k) * 3) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = ((max b 2 + k) * 2 ^ k) * 3 := by ring
      _ ≤ (max b 2 * 3 ^ k) * 3 := Nat.mul_le_mul_right 3 ih
      _ = _ := by rw [pow_succ]; ring

private theorem ordered_bound (b k : ℕ) :
    branches (b + k) b ≤ 3 * 3 ^ (b + k) * 2 ^ b * max b 1 := by
  have hk : (b + k) * 2 ^ k ≤ max b 2 * 3 ^ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left b 2) k)).trans (absorb b k)
  have hc : b + max b 2 ≤ 3 * max b 1 := by omega
  calc
    _ = (3 ^ b * 2 ^ b) * (3 ^ k * b + (b + k) * 2 ^ k) := by simp only [branches, pow_add]; ring
    _ ≤ (3 ^ b * 2 ^ b) * (3 ^ k * b + max b 2 * 3 ^ k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)
    _ = (3 ^ (b + k) * 2 ^ b) * (b + max b 2) := by rw [pow_add]; ring
    _ ≤ (3 ^ (b + k) * 2 ^ b) * (3 * max b 1) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- `branches a b ≤ K(a, b)`, where `K(a, b) = 3 · 3^max(a,b) · 2^min(a,b) · max(min(a,b), 1)`.
The floor at `1` matters at degree zero: `branches 0 4 = 64`. -/
theorem branches_le (a b : ℕ) :
    branches a b ≤ 3 * 3 ^ max a b * 2 ^ min a b * max (min a b) 1 := by
  rcases le_total b a with h | h
  · have he : b + (a - b) = a := by omega
    simpa only [he, max_eq_left h, min_eq_right h] using (ordered_bound b (a - b))
  · have he : a + (b - a) = b := by omega
    have hs : branches a b = branches b a := by unfold branches; ring
    rw [hs, max_eq_right h, min_eq_left h]
    simpa only [he] using (ordered_bound a (b - a))

/-- The unordered child set of one vertex; the root is never its own child. -/
def children {n : ℕ} (t : Shape n) (u : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v ↦ parent? t v = some u

/-- If every vertex of the first tree has at most `d₁` children and every vertex of the second
at most `d₂`, then the split-trial counts summed over all `(n + 1)(m + 1)` vertex pairs are at
most `(n + 1)(m + 1) · K(d₁, d₂)`, with `K` as in `branches_le`. This counts trial indices, not
score evaluations, table construction or the operations of a solver. -/
theorem total_splitTrials_le {n m : ℕ} (t : Shape n) (s : Shape m) (d₁ d₂ : ℕ)
    (ht : ∀ u, (children t u).card ≤ d₁) (hs : ∀ v, (children s v).card ≤ d₂) :
    (∑ u : Fin (n + 1), ∑ v : Fin (m + 1),
      Fintype.card (SplitTrial ↥(children t u) ↥(children s v))) ≤
      (n + 1) * (m + 1) * (3 * 3 ^ max d₁ d₂ * 2 ^ min d₁ d₂ * max (min d₁ d₂) 1) := by
  let B := 3 * 3 ^ max d₁ d₂ * 2 ^ min d₁ d₂ * max (min d₁ d₂) 1
  calc
    _ ≤ ∑ _u : Fin (n + 1), ∑ _v : Fin (m + 1), B := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      rw [card_splitTrial, Fintype.card_coe, Fintype.card_coe]
      refine le_trans ?_ (branches_le d₁ d₂)
      unfold branches
      gcongr <;> first | exact ht _ | exact hs _
    _ = _ := by simp [B, nsmul_eq_mul, Nat.mul_assoc]

end UnorderedTreeAlignment
