/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Testing uniformity of a pair of extracted bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2 and Lemma 6.3, pp. 168–169. Vadhan defines statistical extraction
error and discusses parity. The exact two-output formula below needs no independence or extractor
assumptions.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedBitBiasVariation

/-- **Half the sum of the four cell deviations.** The entries are the masses of
$00,01,10,11$ in that order. The reference is the uniform pair of bits. For probability
tables this equals the largest absolute discrepancy on any subset of outcomes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2 and Lemma 6.3, pp. 168–169. Vadhan defines statistical distance by
tests and gives its absolute-sum representation. Here the reference has four equally likely
atoms. -/
noncomputable def variation (p q r s : ℝ) := (|p-1/4|+|q-1/4|+|r-1/4|+|s-1/4|)/2

private theorem pm (a b : ℝ) : |a+b|+|a-b|=2*max |a| |b| := by
  rcases le_total |a| |b| with h|h
  · rw [max_eq_right h]; rcases le_total 0 b with t|t
    · rw [abs_of_nonneg t] at h ⊢; obtain ⟨l,u⟩ := abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0 ≤ a+b),abs_of_nonpos (by linarith : a-b ≤ 0)]; ring
    · rw [abs_of_nonpos t] at h ⊢; obtain ⟨l,u⟩ := abs_le.mp h
      rw [abs_of_nonpos (by linarith : a+b ≤ 0),abs_of_nonneg (by linarith : 0 ≤ a-b)]; ring
  · rw [max_eq_left h]; rcases le_total 0 a with t|t
    · rw [abs_of_nonneg t] at h ⊢; obtain ⟨l,u⟩ := abs_le.mp h
      rw [abs_of_nonneg (by linarith : 0 ≤ a+b),abs_of_nonneg (by linarith : 0 ≤ a-b)]; ring
    · rw [abs_of_nonpos t] at h ⊢; obtain ⟨l,u⟩ := abs_le.mp h
      rw [abs_of_nonpos (by linarith : a+b ≤ 0),abs_of_nonpos (by linarith : a-b ≤ 0)]; ring

private theorem pmmax (x y : ℝ) : max |x+y| |x-y|=|x|+|y| := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [abs,max_def] at * <;> split_ifs <;> linarith

private theorem joins (a u v : ℝ) : max a u+max a v=max (2*a) (max (a+max u v) (u+v)) := by
  simp only [max_def]; split_ifs <;> linarith

/-- **Exact two-bit uniformity error from three parity biases.** For two possibly dependent
bits with joint masses summing to one, let $x,y,z$ be the sign expectations of the first
bit, the second bit and their parity. The distance from a uniform pair is the larger of
half the largest absolute bias and a quarter of their sum of absolute biases. Thus one
can compute the optimal event discrepancy without listing sixteen events. Nonnegativity
of the four masses is required for the probability interpretation, not for the identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2 and Lemma 6.3, pp. 168–169. Vadhan defines statistical distance and
discusses bit parity. This exact four-atom identity is derived here; it also covers biases of
either sign and zero-mass outcomes. -/
theorem exact_error (p q r s : ℝ) (mass : p + q + r + s = 1) :
    let x := p+q-r-s; let y := p-q+r-s; let z := p-q-r+s
    variation p q r s=max (max |x| (max |y| |z|)/2) ((|x|+|y|+|z|)/4) := by
  intro x y z
  have hp : p-1/4=(x+(y+z))/4 := by dsimp [x,y,z]; linarith
  have hq : q-1/4=(x-(y+z))/4 := by dsimp [x,y,z]; linarith
  have hr : r-1/4=-((x-(y-z))/4) := by dsimp [x,y,z]; linarith
  have hs : s-1/4=-((x+(y-z))/4) := by dsimp [x,y,z]; linarith
  have grouping : variation p q r s=(max |x| |y+z|+max |x| |y-z|)/4 := by
    simp only [variation,hp,hq,hr,hs,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith only [pm x (y+z),pm x (y-z)]
  rw [grouping,joins,pmmax,pm]; simp only [max_def]; split_ifs <;> linarith

end MathlibExt.Probability.PairedBitBiasVariation
