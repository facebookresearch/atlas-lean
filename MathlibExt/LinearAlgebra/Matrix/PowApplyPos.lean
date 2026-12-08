/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Relation

/-!
# Positive entries of the powers of a nonnegative matrix

Let `M` be an entrywise nonnegative square matrix over a finite index type, with entries in a
linearly ordered ring. Some power `M ^ n` has a positive `(i, j)` entry exactly when `j` is reached
from `i` along positive entries of `M`: there are indices `i = k₀, k₁, …, k_m = j`, `m ≥ 0`, with
`0 < M k_a k_(a+1)` for each `a < m`.

## Main results

* `Matrix.exists_pow_apply_pos_iff_reflTransGen`: for entrywise nonnegative `M`,
  `(∃ n, 0 < (M ^ n) i j) ↔ Relation.ReflTransGen (fun a b => 0 < M a b) i j`.

Mathlib's `Matrix.pow_apply_pos_iff_nonempty_path` states the corresponding fact for each fixed
`n`, with the paths of length `n` in the quiver `Matrix.toQuiver M`.

Public helper: `Matrix.exists_pos_entry_compl_of_forall_exists_pow_pos`, which says that if every
`(i, j)` entry is positive in some power, then every set of indices other than `∅` and the whole
index type has a positive entry from one of its indices to an index outside it. It replaces the
private lemma `outgoing` of `Domains/Biology/Ecology/IsothermalTheorem.lean`, whose proof it
adapts.
-/

@[expose] public section

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [LinearOrder R] [IsOrderedRing R]
  [PosMulStrictMono R] [Nontrivial R]

/-- **Positive entries of the powers of a nonnegative matrix.** Let `M` be an entrywise
nonnegative square matrix over a finite index type `ι`, with entries in a linearly ordered ring
`R`, and let `i j : ι`. Some power `M ^ n` has a positive `(i, j)` entry iff `j` is reached from
`i` along positive entries of `M`:
`(∃ n, 0 < (M ^ n) i j) ↔ Relation.ReflTransGen (fun a b => 0 < M a b) i j`.

Source: the proof is adapted from the private lemma `exists_pow_pos_iff_reflTransGen` of
`Domains/Biology/Transcriptomics/VelocityTransitionMatrix.lean`, stated there for real matrices,
which this lemma replaces. Mathlib's `Matrix.pow_apply_pos_iff_nonempty_path` is the
corresponding statement for each fixed `n`, with the paths of length `n` in
`Matrix.toQuiver M`. -/
theorem exists_pow_apply_pos_iff_reflTransGen {M : Matrix ι ι R} (hM : ∀ i j, 0 ≤ M i j)
    (i j : ι) : (∃ n, 0 < (M ^ n) i j) ↔ Relation.ReflTransGen (fun a b => 0 < M a b) i j := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing j with
    | zero =>
      rw [pow_zero, Matrix.one_apply] at hn
      split_ifs at hn with h
      · exact h ▸ .refl
      · exact absurd hn (lt_irrefl 0)
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun l _ =>
        mul_nonneg (pow_apply_nonneg hM n i l) (hM l j)] at hn
      obtain ⟨l, -, hl⟩ := hn
      have h₁ : 0 < (M ^ n) i l := (pow_apply_nonneg hM n i l).lt_of_ne fun h => by
        rw [← h, zero_mul] at hl
        exact lt_irrefl 0 hl
      have h₂ : 0 < M l j := (hM l j).lt_of_ne fun h => by
        rw [← h, mul_zero] at hl
        exact lt_irrefl 0 hl
      exact (ih l h₁).tail h₂
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact (mul_pos hn hbc).trans_le (Finset.single_le_sum (f := fun k => (M ^ n) i k * M k c)
        (fun k _ => mul_nonneg (pow_apply_nonneg hM n i k) (hM k c)) (Finset.mem_univ b))

-- If every entry of a nonnegative matrix is positive in some power, every nonempty set of indices
-- other than the whole index type has a positive entry from one of its indices to an index
-- outside it. Adapted from the private `outgoing` of `IsothermalTheorem`; the proof follows a
-- chain of positive entries from `exists_pow_apply_pos_iff_reflTransGen`.
theorem exists_pos_entry_compl_of_forall_exists_pow_pos {M : Matrix ι ι R}
    (hM : ∀ i j, 0 ≤ M i j) (hirr : ∀ i j, ∃ n, 0 < (M ^ n) i j) {S : Finset ι}
    (hS : S.Nonempty) (hSU : S ≠ Finset.univ) : ∃ i ∈ S, ∃ j ∉ S, 0 < M i j := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    exact hSU (Finset.eq_univ_of_forall h)
  have hpath := (exists_pow_apply_pos_iff_reflTransGen hM i j).mp (hirr i j)
  revert hj
  induction hpath with
  | refl => exact fun hj => absurd hi hj
  | @tail b c _ hbc ih =>
    intro hc
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hc, hbc⟩
    · exact ih hb

end Matrix
