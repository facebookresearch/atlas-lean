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

/-! # Sharp guarantees for a schedule of moving-knife calls -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.KnifeCallingFractions

open Finset

private def leftOver (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (1 - f i) * leftOver f i

/-- **Attainable shares at a stopping round.** Normalize the initial cake value to one. In
round $i<n$ the player calls at fraction $f_i∈[0,1]$ of the remaining value. If somebody
else gets the piece, at most that fraction is lost; this model permits the other participant
to win a tie exactly at the call. At the player's stopping round $k<n$ it gets its stated
fraction; if still waiting at $k=n$, it gets the remainder. The valuation is taken divisible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 11.1.4, p. 194, gives a proportional guarantee
using reciprocal calling fractions. The stopping model and tie rule are defined here. -/
def Attains (n k : ℕ) (f : ℕ → ℝ) (z : ℝ) := k ≤ n ∧ ∃ v : ℕ → ℝ, v 0=1 ∧
  (∀ i < k, v (i + 1) ∈ Set.Icc ((1 - f i) * v i) (v i)) ∧
  z=(if k=n then v k else f k * v k)

private theorem nonneg (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ leftOver f k := by
  induction k with
  | zero => norm_num [leftOver]
  | succ i ih => exact mul_nonneg (sub_nonneg.mpr (hf i).2) ih

/-- **Sharp guarantee against every stopping time.** With fractions $0≤f_i≤1$ and $n$ calls
before the final remainder is awarded, write $v_0=1$ and $v_{i+1}=(1-f_i)v_i$. A guaranteed
share $g$ is feasible against all admissible stopping transcripts exactly when $g≤v_n$ and
$g≤f_iv_i$ at every earlier round. The lower value for each individual round is itself
attainable because all previous allocations may occur at their thresholds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 11.1.4, p. 194, proves the safe share for
one prescribed schedule. The converse and arbitrary-fraction stopping frontier are proved here. -/
theorem guarantee (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (g : ℝ) :
    let v := fun k => ∏ i ∈ range k, (1 - f i)
    (∀ k z, Attains n k f z → g ≤ z) ↔ g ≤ v n ∧ ∀ i < n, g ≤ f i * v i := by
  intro v
  have same (k : ℕ) : v k=leftOver f k := by
    induction k with
    | zero => simp [leftOver, v]
    | succ i ih =>
      change (∏ j ∈ range (i + 1), (1 - f j)) = _; rw [prod_range_succ, leftOver,← ih]; ring
  have down (i : ℕ) : v (i + 1) ∈ Set.Icc ((1 - f i) * v i) (v i) := by
    simp only [same, leftOver]; refine ⟨le_rfl, ?_⟩
    nlinarith [mul_nonneg (hf i).1 (nonneg f hf i)]
  have v0 : v 0=1 := by simp [v]
  constructor
  · intro h; constructor
    · apply h n _; exact ⟨le_rfl, v, v0, fun i _ => down i, by simp⟩
    · intro i lt; apply h i _; exact ⟨lt.le, v, v0, fun j _ => down j, by simp [lt.ne]⟩
  · rintro ⟨final, earlier⟩ k z ⟨cap, w, start, step, rfl⟩
    have bound (i : ℕ) (hi : i ≤ k) : v i ≤ w i := by
      induction i with
      | zero => rw [v0, start]
      | succ i ih =>
        have h := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr (hf i).2)
        exact (by rw [same, leftOver, ← same]; exact h : v (i + 1) ≤ (1 - f i) * w i).trans
          (step i (by omega)).1
    split_ifs with e
    · subst k; exact final.trans (bound n le_rfl)
    · exact (earlier k (lt_of_le_of_ne cap e)).trans
        (mul_le_mul_of_nonneg_left (bound k le_rfl) (hf k).1)

/-- **Uniqueness of proportional calling fractions.** In the normalized stopping model with
$n$ calls and fractions $0≤f_i≤1$, a schedule guarantees $1/(n+1)$ (every attainable share
is at least $1/(n+1)$) precisely when its $i$th fraction is $1/(n+1-i)$ for every $0≤i<n$.
Fractions after the final call have no effect. When each earlier allocation is exactly at
the calling threshold, the successive pieces and the remainder are then all $1/(n+1)$; an
earlier cut can leave more. The one-person case has no calls.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 11.1.4, p. 194, proves sufficiency of the
proportional safe strategy. The sharp converse for this stopping model is proved here. -/
theorem proportional (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ k z, Attains n k f z → 1 / ((n : ℝ) + 1) ≤ z) ↔
    ∀ i < n, f i = 1 / ((n : ℝ) + 1 - i) := by
  let g : ℝ := 1 / ((n : ℝ) + 1)
  let v := fun k => ∏ i ∈ range k, (1 - f i)
  have total (k : ℕ) : (∑ i ∈ range k, f i * v i) + v k=1 := by
    induction k with
    | zero => simp [v]
    | succ i ih => rw [sum_range_succ]; change _ + (∏ j ∈ range (i + 1), (1 - f j)) = _
                   rw [prod_range_succ]; change _ + v i * (1 - f i) = _; linarith
  have ng : ((n : ℝ) + 1) * g=1 := by dsimp [g]; field_simp
  have recurrence (i : ℕ) : v (i + 1) = v i * (1 - f i) := prod_range_succ ..
  have test : (∀ k z, Attains n k f z → g ≤ z) ↔ g ≤ v n ∧ ∀ i < n, g ≤ f i * v i :=
    guarantee n f hf g
  change (∀ k z, Attains n k f z → g ≤ z) ↔ _; rw [test]
  constructor
  · rintro ⟨final, early⟩
    have z (i : ℕ) (hi : i < n) : f i * v i = g := by
      by_contra bad
      have lt := sum_lt_sum (s := range n) (fun j hj => early j (mem_range.mp hj))
        ⟨i, mem_range.mpr hi, (early i hi).lt_of_ne (Ne.symm bad)⟩
      simp only [sum_const, card_range, nsmul_eq_mul] at lt; nlinarith [total n]
    intro i hi
    have pre := total i; have e := sum_congr (s₁ := range i) rfl
      (fun j hj => z j (lt_trans (mem_range.mp hj) hi))
    rw [e, sum_const, card_range, nsmul_eq_mul] at pre
    have den : 0 < (n : ℝ) + 1 - i := by
        have le : (i : ℝ) ≤ n := by exact_mod_cast hi.le
        linarith
    apply (eq_div_iff den.ne').2
    have piece := z i hi; change f i * v i=1 / ((n : ℝ) + 1) at piece
    dsimp [g] at pre; field_simp at piece pre
    nlinarith [congrArg (fun t : ℝ => f i * t) pre]
  · intro calls
    have remn (i : ℕ) (hi : i ≤ n) : v i = ((n : ℝ) + 1 - i) * g := by
      induction i with
      | zero => simpa [v] using ng.symm
      | succ i ih =>
        rw [recurrence, ih (by omega), calls i (by omega), Nat.cast_succ]
        have den : (n : ℝ) + 1 - i ≠ 0 := by
          have le : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
          linarith
        field_simp; ring
    constructor
    · rw [remn n le_rfl]; linarith
    · intro i hi; rw [remn i hi.le, calls i hi]
      have den : (n : ℝ) + 1 - i ≠ 0 := by
        have le : (i : ℝ) ≤ n := by exact_mod_cast hi.le
        linarith
      field_simp; exact le_rfl

end MathlibExt.GameTheory.KnifeCallingFractions
