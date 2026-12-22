/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Discrete optimality for a multicategory quadratic forecast -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForecastTokenExchange

open Finset

/-- **Quadratic loss in token coordinates.** A report $c$ specifies a nonnegative integral
count in each category. At total count $N>0$ its probability vector is $c/N$. For ideal
counts $x=Np$, the squared error in token coordinates is $N^2$ times the expected regret
under the multicategory quadratic reward $s(q,i)=2q_i-\sum_j q_j^2$. Integer counts are
represented in $\mathbb Z$ so differences of reports can have either sign.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2 and Definition 16.3.3, p. 294, introduce
the binary quadratic example and scores with multiple outcomes. This grid loss is defined here. -/
def loss {I : Type*} [Fintype I] (x : I → ℝ) (c : I → ℤ) := ∑ i, ((c i : ℝ) - x i) ^ 2

/-- **A single-token test for global optimality.** In a nonempty finite category set let
$r_i=c_i-x_i$. A nonnegative integral report minimizes loss at its total token count exactly
when $r_i≤r_j+1$ for every positive-count donor $i$ and every destination $j$. Negative
ideal counts are permitted in this algebraic criterion. No token can be taken from a zero
count; ties at the threshold permit a loss-neutral move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.3.3, p. 294, gives a multicategory
forecasting framework. This quadratic token-exchange criterion is proved here. -/
theorem optimal {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) (c : I → ℤ)
    (nn : ∀ i, 0 ≤ c i) : let r := fun i => (c i : ℝ) - x i
    (∀ b : I → ℤ, (∀ i, 0 ≤ b i) → (∑ i, b i) = ∑ i, c i → loss x c ≤ loss x b) ↔
      ∀ i j, 0 < c i → r i ≤ r j + 1 := by
  classical
  intro r; constructor
  · intro all i j haveToken; by_cases same : i=j
    · rw [same]; linarith
    let d := fun k : I => (if k=j then (1:ℤ) else 0) - (if k=i then 1 else 0)
    let b := fun k => c k + d k
    have nonneg (k) : 0 ≤ b k := by dsimp [b, d]; split_ifs <;> grind [nn k]
    have mass : (∑ k, b k) = ∑ k, c k := by
      dsimp [b, d]; rw [sum_add_distrib, sum_sub_distrib]; simp
    have h := sub_nonneg.mpr (all b nonneg mass)
    have id (k) : ((b k : ℝ) - x k) ^ 2 - ((c k : ℝ) - x k) ^ 2 =
        (if k=j then 2 * r j + 1 else 0) + (if k=i then 1 - 2 * r i else 0) := by
      by_cases h₁ : k=j <;> by_cases h₂ : k=i <;> simp_all [b, d, r] <;> ring
    dsimp [loss] at h; rw [← sum_sub_distrib] at h; simp_rw [id] at h
    rw [sum_add_distrib] at h; simp only [sum_ite_eq', mem_univ, ite_true] at h; linarith
  · intro localTest b bn mass
    obtain ⟨j, _, lowest⟩ := exists_min_image univ r univ_nonempty
    let L := 2 * r j + 1; let d := fun i => b i - c i
    have zsum : (∑ i, (d i : ℝ)) = 0 := by exact_mod_cast (show (∑ i, d i)=0 by
      dsimp [d]; rw [sum_sub_distrib, mass, sub_self])
    have point (i) : L * (d i : ℝ) ≤ ((b i : ℝ) - x i) ^ 2 - ((c i : ℝ) - x i) ^ 2 := by
      have low := lowest i (mem_univ _)
      have id : (b i : ℝ) = (c i : ℝ) + (d i : ℝ) := by dsimp [d]; push_cast; ring
      rw [id]; change (2 * r j + 1) * (d i : ℝ) ≤ _
      have expand : ((c i : ℝ) + d i - x i) ^ 2 - ((c i : ℝ) - x i) ^ 2 =
          2 * r i * d i + (d i : ℝ) ^ 2 := by dsimp [r]; ring
      rw [expand]; rcases lt_trichotomy (d i) 0 with neg|zero|pos
      · have donor : 0 < c i := by dsimp [d] at neg; have := bn i; omega
        have small : (d i : ℝ) ≤ -1 := by exact_mod_cast (show d i ≤ -1 by omega)
        have dn : (d i : ℝ) ≤ 0 := by linarith
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (localTest i j donor)) dn,
          mul_nonneg_of_nonpos_of_nonpos (by linarith : (d i : ℝ) + 1 ≤ 0) dn]
      · simp [zero]
      · have one : 1 ≤ (d i : ℝ) := by exact_mod_cast (show 1 ≤ d i by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr low) (by linarith : 0 ≤ (d i : ℝ)),
          mul_nonneg (sub_nonneg.mpr one) (by linarith : 0 ≤ (d i : ℝ))]
    have total := sum_le_sum (s := univ) fun i _ => point i
    rw [← mul_sum, zsum, mul_zero, sum_sub_distrib] at total; exact sub_nonneg.mp total

/-- **Expected quadratic regret on a token grid.** At positive grid denominator $N$ and
probabilities $p_i$ summing to one, the expected reward of the true report minus that of
$q=c/N$ equals the ideal-count loss divided by $N^2$. This algebraic identity still holds
for unnormalized competing reports; an actual forecast requires nonnegative counts totaling
$N$. Hence at fixed denominator minimizing the token loss maximizes expected reward.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, the quadratic example after Remark 16.3.2 and
Definition 16.3.3, p. 294, concern score payments. This grid identity is proved here. -/
theorem expected {I : Type*} [Fintype I] (p : I → ℝ) (mass : (∑ i, p i) = 1) (N : ℝ) (pos : 0 < N)
    (c : I → ℤ) : let score := fun q : I → ℝ => ∑ i, p i * (2 * q i-∑ j, (q j) ^ 2)
    score p - score (fun i => (c i : ℝ) / N) = loss (fun i => N * p i) c / N ^ 2 := by
  intro score; dsimp [score, loss]; simp_rw [mul_sub, sum_sub_distrib,← sum_mul, mass, one_mul]
  rw [sum_div]; simp only [← sum_sub_distrib]; apply sum_congr rfl; intro i _; field_simp; ring

end MathlibExt.GameTheory.ForecastTokenExchange
