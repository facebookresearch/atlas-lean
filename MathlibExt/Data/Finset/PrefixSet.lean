/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin

/-!
# Finsets of prefix indices and values

For a sequence indexed by `Fin n`, `prefixIdx n t` is the set of indices below `t`, and
`prefixSet σ t` contains the values of the sequence `σ` at those indices. The prefix is empty
at `t = 0` and includes all indices for `n ≤ t`. Repeated values appear only once in the finset.

## References

This API retains the names from `CSLibExt.Complexity.BooleanFunctions.Coding`, where it was
originally used for the arithmetic-coding chain rule.
-/

@[expose] public section

namespace StatMech.OSSS.Coding

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The indices `s : Fin n` with `(s : ℕ) < t`: the first `t` positions. -/
def prefixIdx (n : ℕ) (t : ℕ) : Finset (Fin n) := Finset.univ.filter (fun s => (s : ℕ) < t)

/-- The first `t` coordinates of `σ`: the image of `prefixIdx n t` under `σ`. -/
def prefixSet {n : ℕ} (σ : Fin n → E) (t : ℕ) : Finset E := (prefixIdx n t).image σ

omit [Fintype E] in
lemma prefixIdx_zero (n : ℕ) : prefixIdx n 0 = ∅ := by
  unfold prefixIdx; apply Finset.filter_false_of_mem; intro s _; omega

omit [Fintype E] in
lemma prefixIdx_succ_lt (n t : ℕ) (ht : t < n) :
    prefixIdx n (t + 1) = insert (⟨t, ht⟩ : Fin n) (prefixIdx n t) := by
  unfold prefixIdx; ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hs; rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · exact Or.inr h
    · left; exact Fin.ext h
  · rintro (rfl | h)
    · exact Nat.lt_succ_self t
    · exact Nat.lt_succ_of_lt h

omit [Fintype E] in
lemma prefixIdx_ge (n t : ℕ) (ht : n ≤ t) : prefixIdx n t = Finset.univ := by
  unfold prefixIdx; apply Finset.filter_true_of_mem; intro s _; exact lt_of_lt_of_le s.2 ht

omit [Fintype E] in
lemma prefixIdx_self (n : ℕ) : prefixIdx n n = Finset.univ := prefixIdx_ge n n le_rfl

omit [Fintype E] in
lemma prefixIdx_succ_ge (n t : ℕ) (ht : n ≤ t) : prefixIdx n (t + 1) = prefixIdx n t := by
  rw [prefixIdx_ge n t ht, prefixIdx_ge n (t + 1) (by omega)]

omit [Fintype E] in
lemma mem_prefixIdx_lt (n t : ℕ) (ht : t < n) : (⟨t, ht⟩ : Fin n) ∉ prefixIdx n t := by
  unfold prefixIdx; simp

omit [Fintype E] in
lemma mem_prefixSet_iff {n : ℕ} (σ : Fin n → E) (k : ℕ) (e : E) :
    e ∈ prefixSet σ k ↔ ∃ s : Fin n, (s : ℕ) < k ∧ σ s = e := by
  unfold prefixSet prefixIdx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype E] in
lemma prefixSet_zero {n : ℕ} (σ : Fin n → E) : prefixSet σ 0 = ∅ := by
  unfold prefixSet; rw [prefixIdx_zero, Finset.image_empty]

omit [Fintype E] in
lemma prefixSet_succ_lt {n : ℕ} (σ : Fin n → E) (t : ℕ) (ht : t < n) :
    prefixSet σ (t + 1) = insert (σ ⟨t, ht⟩) (prefixSet σ t) := by
  unfold prefixSet; rw [prefixIdx_succ_lt n t ht, Finset.image_insert]

omit [Fintype E] in
lemma prefixSet_succ_ge {n : ℕ} (σ : Fin n → E) (t : ℕ) (ht : n ≤ t) :
    prefixSet σ (t + 1) = prefixSet σ t := by
  unfold prefixSet; rw [prefixIdx_succ_ge n t ht]

lemma prefixSet_card {n : ℕ} (σ : Fin n ≃ E) :
    prefixSet (σ : Fin n → E) n = Finset.univ := by
  unfold prefixSet prefixIdx
  apply Finset.eq_univ_of_forall
  intro e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨σ.symm e, (σ.symm e).2, by simp⟩

end StatMech.OSSS.Coding
