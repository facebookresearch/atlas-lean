/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Reductions
public import CSLibExt.Computability.Languages.PumpingLemma
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Unary languages with unbounded gaps between lengths

A unary word is determined by its length. We use `Cslib.Decidability.unaryLang` for the
language whose set of lengths is the range of a sequence indexed by all natural numbers.
-/

public section

namespace Cslib.Language

open Cslib.Decidability (unaryLang)
open Polynomial

/-- **Unbounded gaps rule out regularity.** Let $f : \mathbb{N} \to \mathbb{N}$ be nondecreasing.
If for every $B$ there is an $n$ with $f(n+1) > f(n) + B$, then the unary language with
word lengths $f(0), f(1), \ldots$ is not regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 3(c), p. 22
(PDF p. 57), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about polynomial lengths; the general gap criterion is not stated there. -/
theorem not_isRegular_unaryLang_range_of_unbounded_gaps {f : ℕ → ℕ} (hf : Monotone f)
    (hgaps : ∀ B, ∃ n, f n + B < f (n + 1)) : ¬(unaryLang (Set.range f)).IsRegular := by
  apply not_isRegular_of_pump_zero
  intro B
  obtain ⟨n, hn⟩ := hgaps B
  refine ⟨List.replicate (f (n + 1)) (), ⟨n + 1, List.length_replicate.symm⟩, ?_, ?_⟩
  · simp only [List.length_replicate]
    omega
  · rintro x y z hsplit hprefix hy ⟨k, hk⟩
    have hlen := congrArg List.length hsplit
    simp only [List.length_replicate, List.length_append] at hlen hk
    have hypos := List.length_pos_iff.mpr hy
    rcases le_or_gt k n with h | h
    · have := hf h
      omega
    · have : f (n + 1) ≤ f k := hf h
      omega

private theorem eval_add_lt_eval_succ (P : Polynomial ℕ) (hd : 2 ≤ P.natDegree) (n : ℕ) :
    P.eval n + n < P.eval (n + 1) := by
  have hc : 0 < P.coeff P.natDegree := by
    rw [coeff_natDegree, Nat.pos_iff_ne_zero, leadingCoeff_ne_zero]
    rintro rfl
    simp at hd
  have hpow : n ^ P.natDegree + n < (n + 1) ^ P.natDegree := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show P.natDegree ≠ 0 by omega)
    have hlt : n ^ m < (n + 1) ^ m := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [hm, pow_succ, pow_succ]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hlt))
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    omega
  have htop : P.coeff P.natDegree * n ^ P.natDegree + n <
      P.coeff P.natDegree * (n + 1) ^ P.natDegree := calc
    _ ≤ P.coeff P.natDegree * (n ^ P.natDegree + n) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left n hc) _
    _ < _ := Nat.mul_lt_mul_of_pos_left hpow hc
  simp only [eval_eq_sum_range, Finset.sum_range_succ]
  have hrest : (∑ i ∈ Finset.range P.natDegree, P.coeff i * n ^ i) ≤
      ∑ i ∈ Finset.range P.natDegree, P.coeff i * (n + 1) ^ i := by
    gcongr
    omega
  omega

/-- **Polynomial word lengths give a nonregular unary language.** If $P$ has natural-number
coefficients and degree at least two, no finite automaton recognizes exactly the words of
length $P(n)$ over a one-letter alphabet, with $n$ ranging over all of $\mathbb{N}$ including zero.

Source: J. Erickson, *Models of Computation* (28 December 2018), Lecture 3, Exercise 3(c), p.
22, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
asks for nonregularity at polynomial lengths of degree at least two, without specifying a
coefficient domain. The result for polynomials over the natural numbers is proved here. -/
theorem not_isRegular_unaryLang_range_eval (P : Polynomial ℕ) (hd : 2 ≤ P.natDegree) :
    ¬(unaryLang (Set.range P.eval)).IsRegular := by
  have h := eval_add_lt_eval_succ P hd
  apply not_isRegular_unaryLang_range_of_unbounded_gaps
  · exact monotone_nat_of_le_succ fun n ↦ by have := h n; omega
  · exact fun B ↦ ⟨B, h B⟩

end Cslib.Language
