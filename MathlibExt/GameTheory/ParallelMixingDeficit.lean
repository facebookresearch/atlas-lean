/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Averaging costs in parallel network games -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ParallelMixingDeficit

open Finset

/-- **Parallel value for two positive branch values.** Combining two branches of resistances
$a,b$ in parallel has effective resistance $ab/(a+b)$. In the series-parallel path game this
quantity is the value of the composite game when the two branch games have values $a,b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, the parallel composition rule and Claim 3.1.5,
p. 57, give this resistance and its game interpretation. -/
def parallel (a b : ℝ) := a * b / (a + b)

/-- **Exact value gained by averaging before parallel composition.** For finitely many
pairs of positive branch values $(a_i,b_i)$ take nonnegative weights $w_i$ of total one.
Let $A,B$ be the separate weighted branch means and let $x=B/(A+B)$. The composite value
at the means exceeds the weighted mean of the individual composite values by precisely
$\sum_i w_i(a_i+b_i)(x-b_i/(a_i+b_i))^2$. Thus the two ways of averaging agree exactly
when each positive-weight pair has the same optimal split as the pair of means.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5 and the preceding parallel rule, p. 57, identify the
path-game value. The inequality contained in this identity is Lehman's series-parallel inequality
(A. Lehman, SIAM Review 4 (1962), 150–151) (not read; unverified). The exact sum-of-squares deficit
and the equality test are proved here; whether that paper states them has not been checked. -/
theorem mixing {I : Type*} [Fintype I] (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (mass : (∑ i, w i) = 1) :
    let A := ∑ i, w i * a i; let B := ∑ i, w i * b i; let x := B / (A + B)
    parallel A B - (∑ i, w i * parallel (a i) (b i)) =
      ∑ i, w i * (a i + b i) * (x - b i / (a i + b i)) ^ 2 ∧
      ((∑ i, w i * parallel (a i) (b i)) = parallel A B ↔
        ∀ i, 0 < w i → x = b i / (a i + b i)) := by
  intro A B x
  have some : ∃ i, 0 < w i := by
    by_contra! no; have z : (∑ i, w i) = 0 := sum_eq_zero fun i _ => le_antisymm (no i) (hw i)
    linarith
  obtain ⟨i₀, wi⟩ := some
  have positive (u : I → ℝ) (hu : ∀ i, 0 < u i) : 0 < ∑ i, w i * u i :=
    (mul_pos wi (hu i₀)).trans_le
      (single_le_sum (fun i _ => mul_nonneg (hw i) (hu i).le) (mem_univ i₀))
  have den := add_pos (positive a ha) (positive b hb)
  have point (u v t : ℝ) (h : 0 < u + v) : u * t ^ 2 + v * (1 - t) ^ 2 - parallel u v =
      (u + v) * (t - v / (u + v)) ^ 2 := by unfold parallel; field_simp [h.ne']; ring
  have opt : A * x ^ 2 + B * (1 - x) ^ 2 = parallel A B := by
    have e := point A B x den; dsimp only [x] at e ⊢
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at e; linarith
  have eq : parallel A B - (∑ i, w i * parallel (a i) (b i)) =
      ∑ i, w i * (a i + b i) * (x - b i / (a i + b i)) ^ 2 := by
    rw [← opt]; dsimp only [A, B]; rw [sum_mul, sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    linear_combination w i * point (a i) (b i) x (add_pos (ha i) (hb i))
  refine ⟨eq, ?_⟩; constructor
  · intro tie i hi
    have nn j : 0 ≤ w j * (a j + b j) * (x - b j / (a j + b j)) ^ 2 :=
      mul_nonneg (mul_nonneg (hw j) (add_pos (ha j) (hb j)).le) (sq_nonneg _)
    have le := single_le_sum (fun j _ => nn j) (mem_univ i); rw [← eq, tie, sub_self] at le
    have h := (mul_eq_zero.mp (le_antisymm le (nn i))).resolve_left
      (mul_pos hi (add_pos (ha i) (hb i))).ne'
    exact sub_eq_zero.mp (by simpa using h)
  · intro all; have z : (∑ i, w i * (a i + b i) * (x - b i / (a i + b i)) ^ 2) = 0 := by
      apply sum_eq_zero; intro i _; rcases (hw i).eq_or_lt with h | h
      · simp [← h]
      · simp [all i h]
    linarith

/-- **Two-configuration deficit.** For branch pairs $(a,b)$ and $(c,d)$ with positive totals
$a+b$ and $c+d$, and mixture weight $t∈[0,1]$, the value gained by mixing first equals
$t(1-t)(ad-bc)^2$ divided by $(a+b)(c+d)$ and by the sum of the mixed branch values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5, p. 57, evaluates the game via resistance. Only
for positive $a$, $b$, $c$ and $d$, the inequality contained in this identity is the two-pair case
of Lehman's series-parallel inequality (A. Lehman, SIAM Review 4 (1962), 150–151) (not read;
unverified). The two-scenario squared-determinant identity is proved here; whether that paper
states it has not been checked. -/
theorem pair_deficit (a b c d t : ℝ) (ha : 0 < a + b) (hc : 0 < c + d)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let A := t * a + (1 - t) * c; let B := t * b + (1 - t) * d
    parallel A B - (t * parallel a b + (1 - t) * parallel c d) =
      t * (1 - t) * (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (A + B)) := by
  intro A B; have h : 0 < A + B := by
    dsimp [A, B]; rcases eq_or_lt_of_le ht.1 with e|e
    · rw [← e]; linarith
    · nlinarith [mul_pos e ha, mul_nonneg (sub_nonneg.mpr ht.2) hc.le]
  dsimp only [A, B, parallel] at *; field_simp [ha.ne', hc.ne', h.ne']; ring

end MathlibExt.GameTheory.ParallelMixingDeficit
