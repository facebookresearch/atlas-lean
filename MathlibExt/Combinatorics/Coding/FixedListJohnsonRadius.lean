/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.JohnsonBound
import Mathlib.Tactic

/-!
# A Johnson radius for a prescribed output list size

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Theorem 7.3.1, pp. 140–143; §7.6, Exercises 7.6–7.8, pp.
152–153. Exercise 7.8 asks for list size at most $L$ with factor $(L-1)/L$ in the Johnson
radius. Here excluding $L+1$ words gives the factor $L/(L+1)$ for that budget.
-/

public section
namespace MathlibExt.Combinatorics.Coding.JohnsonBound

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

variable {α : Type*} [Fintype α] [DecidableEq α] {n d e L : ℕ}

/-- **Finite-list Johnson radius.** Let $C$ be a finite code of positive length $n$ over an
alphabet of $q\ge2$ letters with decidable equality. Distinct codewords differ in at least $d$
positions. Fix a natural list budget $L$ and a nonnegative integer radius $e$. Put
$J_q(x)=(1-1/q)(1-\sqrt{\max\{0,1-qx/(q-1)\}})$. If $e/n<J_q(Ld/((L+1)n))$, every
radius-$e$ Hamming ball contains at most $L$ members of $C$. Hamming distance counts the
coordinates where two words differ.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.3, Theorem 7.3.1 and §7.6, Exercises 7.6–7.8, pp. 140–143,
152–153. Excluding lists of size $L+1$ gives the sharpened factor $L/(L+1)$ here. -/
theorem isListDecodable_fixedRadius (C : Finset (Fin n → α)) (hq : 2 ≤ Fintype.card α)
    (hn : 0 < n) (hdist : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ hammingDist a b)
    (he : (e : ℝ) / n < johnsonRadius (Fintype.card α)
      ((L : ℝ) * d / ((L + 1 : ℝ) * n))) : IsListDecodable C e L := by
  let q := Fintype.card α
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : (0 : ℝ) < L + 1 := by positivity
  have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hn').mp he) hscale
  have hs : (((L + 1) * e : ℕ) : ℝ) < johnsonRadius q
      (((L * d : ℕ) : ℝ) / (((L + 1) * n : ℕ) : ℝ)) * (((L + 1) * n : ℕ) : ℝ) := by
    push_cast; simpa only [mul_left_comm, mul_assoc] using h
  obtain ⟨hr, hg⟩ := qary_johnson_conditions_of_lt_johnsonRadius hq hs
  have hr' : q * e ≤ (q - 1) * n := by
    apply le_of_lt; apply Nat.lt_of_mul_lt_mul_left (a := L + 1)
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hr
  intro y
  let S := C.filter fun c ↦ hammingDist y c ≤ e
  change S.card ≤ L
  have hc := qary_johnson_bound S y hq hr' (fun a ha b hb ↦
    hdist a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) (fun c hc ↦ (mem_filter.mp hc).2)
  let A : ℤ := (q - 1 : ℤ) * n * d
  let G : ℤ := (q - 1 : ℤ) * ((n : ℤ) - e) ^ 2 + (e : ℤ) ^ 2 -
    (q - 1 : ℤ) * n * ((n : ℤ) - d)
  have hbig : ((L : ℤ) + 1) * G > A := by
    push_cast at hg
    have hmul : 0 < ((L : ℤ) + 1) * (((L : ℤ) + 1) * G - A) := by
      dsimp [G, A, q]; linear_combination hg
    have hp := (mul_pos_iff_of_pos_left (by positivity : (0 : ℤ) < L + 1)).mp hmul
    linarith
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by dsimp [q]; omega) (by positivity)) (by positivity)
  have hG : 0 < G := (mul_pos_iff_of_pos_left (by positivity : (0 : ℤ) < L + 1)).mp
    (hA.trans_lt hbig)
  change (S.card : ℤ) * G ≤ A at hc
  by_contra! hbad
  have hh : (L : ℤ) + 1 ≤ S.card := by exact_mod_cast hbad
  exact (not_le_of_gt hbig) ((mul_le_mul_of_nonneg_right hh hG.le).trans hc)

/-- **Prescribed-list form of the Johnson bound.** Take a finite code of length $n>0$ over a
finite alphabet of size $q\ge2$ with decidable equality, with at least $d$ differing symbols
between any two distinct words. For natural $L\ge1$ and integer radius $e\ge0$, suppose
$e/n<J_q(\max\{L-1,0\}d/(Ln))$, where $J_q(x)=(1-1/q)(1-\sqrt{\max\{0,1-qx/(q-1)\}})$.
Every ball of radius $e$ then contains fewer than $L$ codewords, hence at most $L$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.8, p. 153, for the list budget $L$; the strict
radius hypothesis also gives the displayed count below $L$. -/
theorem card_ball_lt_of_fixedList (C : Finset (Fin n → α)) (hq : 2 ≤ Fintype.card α)
    (hn : 0 < n) (hL : 1 ≤ L) (hdist : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → d ≤ hammingDist a b)
    (he : (e : ℝ) / n < johnsonRadius (Fintype.card α)
      (((L - 1 : ℕ) : ℝ) * d / ((L : ℝ) * n))) (y : Fin n → α) :
    (C.filter fun c ↦ hammingDist y c ≤ e).card < L := by
  have h : ((L - 1 : ℕ) : ℝ) + 1 = L := by exact_mod_cast Nat.sub_add_cancel hL
  have h' := isListDecodable_fixedRadius (L := L - 1) C hq hn hdist (by rwa [h]) y
  omega

end MathlibExt.Combinatorics.Coding.JohnsonBound
