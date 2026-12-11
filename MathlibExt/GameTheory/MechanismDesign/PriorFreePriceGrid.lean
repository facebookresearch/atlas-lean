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

/-! # Competitive posted prices on a finite grid -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorFreePriceGrid

open Finset

/-- **Expected receipts at an indexed value.** A seller posts grid price $v_i$ with probability
$p_i$ independently of the buyer. Values and prices lie on the same positive increasing grid;
a buyer at $v_k$ accepts precisely prices at indices $i≤k$, including its own. The buyer's
value is fixed. Only the seller's price is random.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 15.6.3, p. 281, rules out a universal
positive revenue fraction for unrestricted values. This finite grid benchmark is defined here. -/
def receipts (v p : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k + 1), v i * p i

/-- **Relative price increments.** For positive increasing levels $v_0,\ldots,v_n$, the
unnormalized weight for the first price is one. Weight $i>0$ is the price increase since the
preceding level divided by the current price. These are increments relative to the new level,
not the previous level. Equal adjacent levels may equivalently be combined.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 15.6.3, p. 281, treats unrestricted values.
The grid-specific equalization weights are introduced here. -/
def increment (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (v (i + 1) - v i) / v (i + 1)

private theorem accounting (v p : ℕ → ℝ) (pos : ∀ i, 0 < v i) (n : ℕ) :
    (∑ i ∈ range (n + 1), p i) = receipts v p n / v n +
      ∑ i ∈ range n, receipts v p i * (1 / v i - 1 / v (i + 1)) := by
  induction n with
  | zero => simp [receipts, ne_of_gt (pos 0)]
  | succ n ih =>
    have more : receipts v p (n + 1) = receipts v p n + v (n + 1) * p (n + 1) := sum_range_succ ..
    rw [sum_range_succ, ih, more,
      sum_range_succ (fun i => receipts v p i * (1 / v i - 1 / v (i + 1)))]
    field_simp [(pos n).ne', (pos (n + 1)).ne']; ring

/-- **Sharp price-grid guarantee.** Let $n+1$ ordered strictly positive buyer values be given,
with strictly rising prices. Among all distributions posting those prices, the largest uniform
fraction of buyer value collected in expectation is the reciprocal of the total relative
increment weight. Posting each price with its normalized increment weight collects precisely
that fraction at every possible buyer value. There is no prior on buyer values, and the result
includes a single-price grid.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 15.6.3, p. 281, explains the impossibility of
a constant guarantee over unrestricted values. The exact finite-grid optimum and the equalizing
lottery are proved here. -/
theorem optimum (v : ℕ → ℝ) (pos : ∀ i, 0 < v i) (ordered : StrictMono v) (n : ℕ) :
    let W := ∑ i ∈ range (n + 1), increment v i
    let p := fun i => increment v i / W
    (∀ i, 0 ≤ p i) ∧ (∑ i ∈ range (n + 1), p i)=1 ∧
      (∀ k ≤ n, receipts v p k = v k / W) ∧
      IsGreatest {t : ℝ | ∃ q : ℕ → ℝ, (∀ i ≤ n, 0 ≤ q i) ∧ (∑ i ∈ range (n + 1), q i)=1 ∧
        ∀ k ≤ n, t * v k ≤ receipts v q k} (1 / W) := by
  intro W p
  have inc (i : ℕ) : 0 < increment v i := by
    cases i with
    | zero => norm_num [increment]
    | succ i => exact div_pos (sub_pos.mpr (ordered (Nat.lt_succ_self _))) (pos _)
  have Wpos : 0 < W := sum_pos (fun i _ => inc i) (nonempty_range_iff.mpr (by omega))
  have pn (i : ℕ) : 0 ≤ p i := div_nonneg (inc i).le Wpos.le
  have pm : (∑ i ∈ range (n + 1), p i)=1 := by dsimp only [p]; rw [← sum_div, div_self Wpos.ne']
  have rev (k : ℕ) : receipts v p k = v k / W := by
    induction k with
    | zero => simp [receipts, p, increment, div_eq_mul_inv]
    | succ k ih =>
      change (∑ i ∈ range (k + 1 + 1), v i * p i) = _; rw [sum_range_succ]
      change receipts v p k + v (k + 1) * p (k + 1) = _; rw [ih]; dsimp [p, increment]
      field_simp [(pos (k + 1)).ne', Wpos.ne']; ring
  refine ⟨pn, pm, fun k _ => rev k,
    ⟨⟨p, fun i _ => pn i, pm, fun i _ => by rw [rev]; exact le_of_eq (by ring)⟩, ?_⟩⟩
  rintro t ⟨q, _, qm, safe⟩
  have coef (i : ℕ) : 0 ≤ 1 / v i - 1 / v (i + 1) := sub_nonneg.mpr
    (div_le_div_of_nonneg_left zero_le_one (pos i) (ordered (Nat.lt_succ_self _)).le)
  have lower := sum_le_sum (s := range n) (fun i hi =>
    mul_le_mul_of_nonneg_right (safe i (Nat.le_of_lt (mem_range.mp hi))) (coef i))
  have endp := div_le_div_of_nonneg_right (safe n le_rfl) (pos n).le
  have acc := accounting v q pos n; rw [qm] at acc
  have identity : t * v n / v n + (∑ i ∈ range n, t * v i * (1 / v i - 1 / v (i + 1))) = t * W := by
    rw [mul_div_cancel_right₀ _ (pos n).ne']; dsimp only [W]
    rw [sum_range_succ' (fun i => increment v i), increment, mul_add, mul_sum]
    simp only [mul_one]; rw [add_comm]; congr 1; apply sum_congr rfl; intro i _
    dsimp [increment]; field_simp [(pos i).ne', (pos (i + 1)).ne']
  apply (le_div_iff₀ Wpos).2; linarith

end MathlibExt.GameTheory.PriorFreePriceGrid
