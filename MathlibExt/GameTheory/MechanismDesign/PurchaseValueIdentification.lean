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

/-! # Valuations inferred from threshold-purchase decisions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PurchaseValueIdentification
open Finset

/-- **Surplus loss of a threshold-purchase log.** Across a finite list of opportunities,
let $c_i$ be a recorded rival price, $w_i≥0$ its weight and $s_i$ the observed decision
to buy. At a common valuation $v$, the best surplus at that price is $\max(0,v-c_i)$.
Subtract the observed surplus, which is $v-c_i$ for a purchase and zero for a rejection.
Sum the differences with weights $w_i$. At equality either decision has zero loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 14.2.3, p. 237, concerns truthfulness
at fixed rival bids. The weighted inverse loss is defined here. -/
def loss {I : Type*} [Fintype I] (c w : I → ℝ) (s : I → Bool) (v : ℝ) :=
  ∑ i, w i * (max 0 (v - c i) - (if s i then v - c i else 0))

private theorem gap {I : Type*} [Finite I] (c : I → ℝ) (x : ℝ) :
    ∃ ε > 0, ∀ i, c i ≠ x → ε ≤ |c i - x| := by
  classical
  let := Fintype.ofFinite I
  suffices H : ∀ t : Finset I, ∃ ε > 0, ∀ i ∈ t, c i ≠ x → ε ≤ |c i - x| by
    obtain ⟨ε, p, h⟩ := H univ; exact ⟨ε, p, fun i => h i (mem_univ _)⟩
  intro t; induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    obtain ⟨d, p, h⟩ := ih; by_cases eq : c a=x
    · exact ⟨d, p, by simpa [eq] using h⟩
    · refine ⟨min d |c a - x|, lt_min p (abs_pos.mpr (sub_ne_zero.mpr eq)), ?_⟩
      intro i hi ne; rcases mem_insert.mp hi with rfl|hi
      · exact min_le_right ..
      · exact (min_le_left ..).trans (h i hi ne)

/-- **All least-loss valuations are weighted quantiles of the recorded thresholds.** Put
$B$ equal to the total purchase weight. A real value $x$ minimizes weighted surplus loss
exactly when the weight of prices strictly below it is at most $B$ and the weight of prices
at or below it is at least $B$. At any such value the minimum loss is the weighted sum of
purchase prices minus the weighted sum of prices strictly below $x$, plus $x$ times the
weight strictly below $x$ minus $xB$. The minimum is zero exactly when every positive-weight
purchase costs at most $x$ and every positive-weight rejection costs at least $x$.
Zero weights, repeated prices and empty purchase or rejection logs are permitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 14.2.3, p. 237, gives truthful bidding
against fixed opponents. The inverse quantile and residual tests are proved here. -/
theorem audit {I : Type*} [Fintype I] (c w : I → ℝ) (s : I → Bool) (nn : ∀ i, 0 ≤ w i) (x : ℝ) :
    let B := ∑ i, if s i then w i else 0
    let L := ∑ i, if c i<x then w i else 0; let U := ∑ i, if c i≤x then w i else 0
    ((∀ y, loss c w s x ≤ loss c w s y) ↔ L ≤ B ∧ B ≤ U) ∧
      loss c w s x=(∑ i, if s i then w i * c i else 0)-
        (∑ i, if c i<x then w i * c i else 0) + x * (L - B) ∧
      (loss c w s x=0 ↔ ∀ i, 0<w i → (if s i then c i ≤ x else x ≤ c i)) := by
  classical
  intro B L U
  let P := fun i v => w i * (max 0 (v - c i) - (if s i then v - c i else 0))
  have calcDiff (y : ℝ) : loss c w s y - loss c w s x=∑ i, (P i y - P i x) := by
    rw [sum_sub_distrib]; rfl
  let K := fun (i : I) (a : Prop) [Decidable a] => (if a then w i else 0) - (if s i then w i else 0)
  have sumL y : (∑ i, K i (c i<x) * (y - x))=(L - B) * (y - x) := by
    simp only [K, L, B,← sum_mul, sum_sub_distrib]
  have sumU y : (∑ i, K i (c i≤x) * (y - x))=(U - B) * (y - x) := by
    simp only [K, U, B,← sum_mul, sum_sub_distrib]
  have bound i y (a : Prop) [Decidable a] (yes : a → c i ≤ x) (no : ¬a → x ≤ c i) :
      K i a * (y - x) ≤ P i y - P i x := by
    dsimp [K, P]; by_cases h : a <;> cases hs : s i <;>
      simp only [h,↓reduceIte, Bool.false_eq_true] <;>
      first | rw [max_eq_right (sub_nonneg.mpr (yes h))] | rw [max_eq_left (sub_nonpos.mpr (no h))]
    all_goals nlinarith [mul_le_mul_of_nonneg_left (le_max_left 0 (y - c i)) (nn i),
      mul_le_mul_of_nonneg_left (le_max_right 0 (y - c i)) (nn i)]
  obtain ⟨d, dp, g⟩ := gap c x
  have exactL i : K i (c i<x) * ((x - d) - x)=P i (x - d) - P i x := by
    by_cases h : c i<x
    · have z := g i h.ne; rw [abs_of_neg (sub_neg.mpr h)] at z
      simp [K, P, h, max_eq_right (by linarith : 0 ≤ x - d - c i),
        max_eq_right (sub_nonneg.mpr h.le)]
      cases s i <;> simp; ring
    · have xc := le_of_not_gt h; simp [K, P, h, max_eq_left (by linarith : x - d - c i ≤ 0),
        max_eq_left (sub_nonpos.mpr xc)]; cases s i <;> simp; ring
  have exactU i : K i (c i≤x) * ((x + d) - x)=P i (x + d) - P i x := by
    by_cases h : c i≤x
    · simp [K, P, h, max_eq_right (by linarith : 0 ≤ x + d - c i)]
      cases s i <;> simp; ring
    · have hx := lt_of_not_ge h; have z := g i hx.ne'; rw [abs_of_pos (sub_pos.mpr hx)] at z
      simp [K, P, h, max_eq_left (by linarith : x + d - c i ≤ 0),
        max_eq_left (sub_nonpos.mpr hx.le)]
      cases s i <;> simp; ring
  constructor
  · constructor
    · intro h; have left := h (x - d); have right := h (x + d)
      have a := calcDiff (x - d); have b := calcDiff (x + d)
      rw [← sum_congr rfl (fun i _ => exactL i), sumL] at a
      rw [← sum_congr rfl (fun i _ => exactU i), sumU] at b
      constructor <;> by_contra! bad
      · nlinarith [mul_pos (sub_pos.mpr bad) dp]
      · nlinarith [mul_pos (sub_pos.mpr bad) dp]
    · rintro ⟨le, hi⟩ y; apply sub_nonneg.mp; rw [calcDiff]; rcases le_total x y with xy|yx
      · apply le_trans _ (sum_le_sum fun i _ => bound i y (c i≤x) id (fun h => (lt_of_not_ge h).le))
        rw [sumU]; exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr xy)
      · apply le_trans _ (sum_le_sum fun i _ => bound i y (c i<x) (fun h => h.le) le_of_not_gt)
        rw [sumL]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (sub_nonpos.mpr yx)
  · constructor
    · dsimp [loss, L, B]; simp_rw [mul_sub, mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro i _; by_cases h : c i<x
      · cases e : s i <;> simp [h, max_eq_right (sub_nonneg.mpr h.le)]; ring
      · have le := le_of_not_gt h
        cases e : s i <;> simp [h, max_eq_left (sub_nonpos.mpr le)]; ring
    · have hz i : 0 ≤ P i x := by
        dsimp [P]; cases s i
        · simp only [Bool.false_eq_true, ite_false, sub_zero]
          exact mul_nonneg (nn i) (le_max_left ..)
        · exact mul_nonneg (nn i) (sub_nonneg.mpr (le_max_right ..))
      rw [show loss c w s x=∑ i, P i x from rfl, sum_eq_zero_iff_of_nonneg (fun i _ => hz i)]
      constructor
      · intro h i p; have q := (mul_eq_zero.mp (h i (mem_univ _))).resolve_left p.ne'
        cases e : s i <;> simp [e] at q ⊢ <;> grind
      · intro h i _; by_cases p : 0<w i
        · have q := h i p; cases e : s i <;> simp [e] at q <;> simp [P, e] <;> grind
        · have z : w i=0 := le_antisymm (le_of_not_gt p) (nn i); simp [P, z]

end MathlibExt.GameTheory.PurchaseValueIdentification
