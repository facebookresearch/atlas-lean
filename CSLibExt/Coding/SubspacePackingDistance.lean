/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.Field.ZMod

/-!
# Distance in a family of disjoint binary subspaces

Source: posed as an exercise, for codes of equal size, in V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.6(1), p. 196.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset

/-- **Distance from subspace packing.** Let $(C_i)_{i\in I}$ be a finite indexed family of binary
linear codes of length $n$, with $C_i\cap C_j=\{0\}$ whenever $i\ne j$. If, for a nonnegative
integer $r$, $|I|$ exceeds the number of nonzero binary words of length $n$ and weight at most $r$,
then some $C_i$ has minimum distance at least $r+1$.

Source: posed as an exercise in V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.6(1), p. 196, for codes of equal size. The
extension to codes of different dimensions is proved here. -/
theorem exists_le_minDist_of_subspace_packing {I : Type*} [Fintype I] {n : ℕ}
    (C : I → LinearCode (ZMod 2) (Fin n)) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (r : ℕ) (h : (∑ w ∈ range r, n.choose (w + 1)) < Fintype.card I) :
    ∃ i, ((r + 1 : ℕ) : ℕ∞) ≤ (C i).minDist := by
  classical
  by_contra! hbad
  have hw (i : I) : ∃ x ∈ C i, x ≠ 0 ∧ hammingNorm x ≤ r := by
    by_contra! hnone
    apply (hbad i).not_ge
    rw [minDist_eq_minWeight, le_minWeight_iff]
    intro x hx hne
    exact_mod_cast hnone x hx hne
  choose x hx hn hl using hw
  let B := (Hamming.ball (0 : Fin n → ZMod 2) r).erase 0
  have hf (i) : x i ∈ B := mem_erase.mpr ⟨hn i, Hamming.mem_ball.mpr (by simpa using hl i)⟩
  let f (i : I) : B := ⟨x i, hf i⟩
  have hinj : Function.Injective f := by
    intro i j hh
    by_contra hij
    have he : x i = x j := congrArg Subtype.val hh
    have hm : x i ∈ C i ⊓ C j := ⟨hx i, he ▸ hx j⟩
    rw [(hd hij).eq_bot, Submodule.mem_bot] at hm
    exact hn i hm
  have hc := Fintype.card_le_of_injective f hinj
  have hB : B.card = ∑ w ∈ range r, n.choose (w + 1) := by
    rw [show B = _ from rfl, card_erase_of_mem (by simp)]
    simp [Hamming.card_ball, ZMod.card, sum_range_succ']
  rw [Fintype.card_coe, hB] at hc
  exact h.not_ge hc

end Cslib.CodingTheory.LinearCode
