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

For a sequence indexed by `Fin n`, `prefixIdx n t` is the finset of indices below `t`, and
`prefixSet σ t` contains the values of the sequence `σ` at those indices. Both prefixes are
empty at `t = 0` and stop growing once `n ≤ t`. Values in `prefixSet σ t` require decidable
equality and appear only once, even when `σ` repeats a value.

## References

This API comes from `CSLibExt.Complexity.BooleanFunctions.Coding`, where it was originally
used for the arithmetic-coding chain rule.
-/

@[expose] public section

namespace Finset

/-- **Prefix indices.** The indices `i : Fin n` with `i.val < t`. The prefix contains all indices
when `n ≤ t` and none when `t = 0`. -/
def prefixIdx (n : ℕ) (t : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < t)

section

variable {E : Type*} [DecidableEq E]

/-- **Prefix values.** For a sequence `σ : Fin n → E` with decidable equality on `E`, the finset
of distinct values at indices below `t`. Only indices in `Fin n` contribute. -/
def prefixSet {n : ℕ} (σ : Fin n → E) (t : ℕ) : Finset E := (prefixIdx n t).image σ

/-- **Empty index prefix.** A prefix of length zero has no indices. -/
lemma prefixIdx_zero (n : ℕ) : prefixIdx n 0 = ∅ := by
  unfold prefixIdx; apply Finset.filter_false_of_mem; intro i _; omega

/-- **Extend the index prefix.** If `t < n`, the index prefix of length `t + 1` inserts the
index `t` into the prefix of length `t`. -/
lemma prefixIdx_succ_lt (n t : ℕ) (ht : t < n) :
    prefixIdx n (t + 1) = insert (⟨t, ht⟩ : Fin n) (prefixIdx n t) := by
  unfold prefixIdx; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact Or.inr h
    · left; exact Fin.ext h
  · rintro (rfl | h)
    · exact Nat.lt_succ_self t
    · exact Nat.lt_succ_of_lt h

/-- **Saturated index prefix.** If `n ≤ t`, the index prefix of length `t` is all of `Fin n`. -/
lemma prefixIdx_ge (n t : ℕ) (ht : n ≤ t) : prefixIdx n t = Finset.univ := by
  unfold prefixIdx; apply Finset.filter_true_of_mem; intro i _; exact lt_of_lt_of_le i.2 ht

/-- **Full index prefix.** A prefix of length `n` contains every index in `Fin n`. -/
lemma prefixIdx_self (n : ℕ) : prefixIdx n n = Finset.univ := prefixIdx_ge n n le_rfl

/-- **Index prefix past the end.** If `n ≤ t`, extending the index prefix from `t` to `t + 1`
does not change it. -/
lemma prefixIdx_succ_ge (n t : ℕ) (ht : n ≤ t) : prefixIdx n (t + 1) = prefixIdx n t := by
  rw [prefixIdx_ge n t ht, prefixIdx_ge n (t + 1) (by omega)]

/-- **First index outside the prefix.** If `t < n`, the index `t` does not belong to the index
prefix of length `t`. -/
lemma notMem_prefixIdx_self (n t : ℕ) (ht : t < n) : (⟨t, ht⟩ : Fin n) ∉ prefixIdx n t := by
  unfold prefixIdx; simp

/-- **Membership in the value prefix.** With decidable equality on `E`, a value `e : E` is in the
prefix of length `k` of `σ : Fin n → E` exactly when `σ i = e` for some index `i.val < k`. -/
lemma mem_prefixSet_iff {n : ℕ} (σ : Fin n → E) (k : ℕ) (e : E) :
    e ∈ prefixSet σ k ↔ ∃ i : Fin n, i.val < k ∧ σ i = e := by
  unfold prefixSet prefixIdx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Empty value prefix.** For a sequence into a type with decidable equality, the prefix of
length zero has no values. -/
lemma prefixSet_zero {n : ℕ} (σ : Fin n → E) : prefixSet σ 0 = ∅ := by
  unfold prefixSet; rw [prefixIdx_zero, Finset.image_empty]

/-- **Extend the value prefix.** With decidable equality on the values, if `t < n`, extending the
prefix from `t` to `t + 1` inserts the value at index `t` into the prefix finset. -/
lemma prefixSet_succ_lt {n : ℕ} (σ : Fin n → E) (t : ℕ) (ht : t < n) :
    prefixSet σ (t + 1) = insert (σ ⟨t, ht⟩) (prefixSet σ t) := by
  unfold prefixSet; rw [prefixIdx_succ_lt n t ht, Finset.image_insert]

/-- **Value prefix past the end.** With decidable equality on the values, if `n ≤ t`, extending
a `Fin n`-indexed value prefix from `t` to `t + 1` does not change its finset. -/
lemma prefixSet_succ_ge {n : ℕ} (σ : Fin n → E) (t : ℕ) (ht : n ≤ t) :
    prefixSet σ (t + 1) = prefixSet σ t := by
  unfold prefixSet; rw [prefixIdx_succ_ge n t ht]

end

/-- **Full value prefix of an equivalence.** If `E` is a finite type with decidable equality and
`σ : Fin n ≃ E` is an equivalence, the value prefix of length `n` contains every element of `E`. -/
lemma prefixSet_self_eq_univ {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
    (σ : Fin n ≃ E) : prefixSet (σ : Fin n → E) n = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  exact (mem_prefixSet_iff σ n e).2 ⟨σ.symm e, (σ.symm e).2, by simp⟩

end Finset
