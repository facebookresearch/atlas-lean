/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall

/-!
# Perfect binary repetition codes of odd length

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.24, p. 49. The exercise asks for attainment of the
Hamming bound by binary repetition at odd lengths. Here the two decoding balls are shown to
partition the cube.
-/

public section

namespace Hamming

open Finset

private lemma constant_distances {n : ℕ} (y : Fin n → Bool) :
    hammingDist (fun _ ↦ false) y + hammingDist (fun _ ↦ true) y = n := by
  have hc := univ.card_filter_add_card_filter_not (fun i ↦ false ≠ y i)
  have hp (i : Fin n) : true ≠ y i ↔ ¬ false ≠ y i := by cases y i <;> decide
  simpa only [hammingDist, hp, card_univ, Fintype.card_fin] using hc

/-- **Perfect decoding of binary repetition.** At length $2t+1$, each received word lies
within Hamming distance $t$ of precisely one of the two constant words.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.24, p. 49, for attainment of the Hamming bound;
this states the corresponding partition into balls. -/
theorem existsUnique_repetition_ball (t : ℕ) (y : Fin (2 * t + 1) → Bool) :
    ∃! b : Bool, y ∈ ball (fun _ ↦ b) t := by
  have hs := constant_distances y
  simp only [mem_ball]
  by_cases h : hammingDist (fun _ ↦ false) y ≤ t
  · refine ⟨false, h, ?_⟩
    intro b hb; cases b
    · rfl
    · omega
  · refine ⟨true, by omega, ?_⟩
    intro b hb; cases b
    · contradiction
    · rfl

/-- **Equality in the binary sphere-packing count.** At odd length $n=2t+1$, the two
radius-$t$ balls of the repetition code account for $2^n$ words in total:
$2\sum_{j=0}^t\binom{n}{j}=2^n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.24, p. 49. The exercise asks to show equality in
the Hamming bound for odd binary repetition. Here the sphere-packing equality is proved as
twice the lower-half binomial sum at length 2t+1. -/
theorem repetition_sphere_packing_eq (t : ℕ) :
    2 * (∑ j ∈ range (t + 1), (2 * t + 1).choose j) = 2 ^ (2 * t + 1) := by
  let B (b : Bool) := ball (fun _ : Fin (2 * t + 1) ↦ b) t
  have hu : B false ∪ B true = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨b, hb, _⟩ := existsUnique_repetition_ball t y
    cases b
    · exact mem_union_left _ hb
    · exact mem_union_right _ hb
  have hd : Disjoint (B false) (B true) := by
    rw [disjoint_left]
    intro y h₀ h₁
    exact Bool.false_ne_true ((existsUnique_repetition_ball t y).unique h₀ h₁)
  have hc := card_union_of_disjoint hd
  rw [hu, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  simpa [B, two_mul] using hc.symm

end Hamming
