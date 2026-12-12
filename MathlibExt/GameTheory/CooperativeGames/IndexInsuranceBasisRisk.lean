/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The loading threshold and irreducible loss of a binary index contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IndexInsuranceBasisRisk

/-- **Mean-variance cost of a binary index indemnity.** Unit loss occurs with probability
$p$, the index triggers with probability $q$, and both happen with probability $z$.
The indemnity pays $x$ when the index triggers, even in a no-loss state; its premium is
$(q+l)x$ including loading $l$ per unit. The policyholder minimizes mean outlay plus
$r/2$ times its variance. Premiums are nonrandom, so the variance uses the retained loss
before the premium. All four joint states are assigned their actual probabilities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns splitting a
common sum. The index contract and four-state risk account are defined here. -/
def bill (p q z l r x : ℝ) :=
  let m := p - q * x
  p + l * x+
    r / 2 * (z * (1 - x - m) ^ 2 + (p - z) * (1 - m) ^ 2 + (q - z) * (-x - m) ^ 2+
      (1 - p - q + z) * m ^ 2)

/-- **Basis risk survives optimal index coverage and creates an exact loading cutoff.**
Assume all four joint states have strictly positive probability, $r>0$ and $l≥0$. Write
$C=z-pq$ and $V=q(1-q)$. The unique optimal payout in $[0,1]$ is the positive part of
$C-l/r$, divided by $V$. Its improvement over no cover is $rVx^2/2$ at that payout $x$;
a positive observed optimum identifies $l=r(C-Vx)$. Even at zero loading, the variance
of loss net of any payout has a strictly positive floor: the sum of the conditional
loss variances weighted by the trigger probabilities. This excludes a perfectly aligned
index. A positive loading can eliminate demand even when the index is informative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, discusses sharing.
The loading, residual-risk floor and payout identification are derived here. -/
theorem loaded (p q z l r : ℝ) (both : 0 < z) (lossOnly : z < p) (triggerOnly : z < q)
    (neither : 0 < 1 - p - q + z) (loading : 0 ≤ l) (risk : 0 < r) :
    let C := z - p * q; let V := q * (1 - q); let K := max 0 (C - l / r) / V
    let floor := z * (q - z) / q + (p - z) * (1 - p - q + z) / (1 - q)
    K ∈ Set.Ico 0 1 ∧ (0 < K ↔ l < r * C) ∧
      (∀ x ≥ 0, bill p q z l r K ≤ bill p q z l r x ∧ (bill p q z l r x=bill p q z l r K ↔ x=K)) ∧
      bill p q z l r 0 - bill p q z l r K=r * V * K ^ 2 / 2 ∧
      (0 < K → l=r * (C - V * K)) ∧ 0 < floor ∧
      ∀ x : ℝ, 2 * (bill p q z 0 r x - p) / r=floor + V * (x - C / V) ^ 2 := by
  intro C V K floor
  have qp := both.trans triggerOnly; have qu : 0 < 1 - q := by linarith
  have vp : 0 < V := mul_pos qp qu; have vsmall : C < V := by
    dsimp [C, V]
    nlinarith only [mul_pos qp (sub_pos.mpr lossOnly), mul_pos qu (sub_pos.mpr triggerOnly)]
  have non : 0 ≤ K := div_nonneg (le_max_left ..) vp.le
  have small : K < 1 :=
    (div_lt_one vp).2 (max_lt vp (by linarith only [vsmall, div_nonneg loading risk.le]))
  have enter : 0 < K ↔ l < r * C := by
    dsimp [K]; rw [div_pos_iff_of_pos_right vp, lt_max_iff]; simp only [lt_irrefl, false_or]
    rw [sub_pos, div_lt_iff₀ risk]; constructor <;> intro h <;> linarith only [h]
  have form x f : bill p q z f r x=p + f * x + r / 2 * (p * (1 - p) - 2 * C * x + V * x ^ 2) := by
    dsimp [bill, C, V]; ring
  have val : K * V=max 0 (C - l / r) := div_mul_cancel₀ _ vp.ne'
  have fee : l / r * r=l := div_mul_cancel₀ _ risk.ne'
  have id (pos : 0 < K) : l=r * (C - V * K) := by
    have active := enter.1 pos
    rw [max_eq_right (by apply sub_nonneg.mpr; apply (div_le_iff₀ risk).2; linarith)] at val
    linear_combination r * val - fee
  have zero (eq : K=0) : 0 ≤ l - r * C := by by_contra! low; have := enter.2 (by linarith); linarith
  have gap x : bill p q z l r x - bill p q z l r K=
      r * V * (x - K) ^ 2 / 2 + (l - r * C + r * V * K) * (x - K) := by rw [form, form]; ring
  have extra x (nx : 0 ≤ x) : 0 ≤ (l - r * C + r * V * K) * (x - K) := by
    rcases eq_or_lt_of_le non with k|k
    · rw [← k]; simpa using mul_nonneg (zero k.symm) nx
    · rw [id k]; ring_nf; exact le_rfl
  have fl : 0 < floor := add_pos (div_pos (mul_pos both (sub_pos.mpr triggerOnly)) qp)
    (div_pos (mul_pos (sub_pos.mpr lossOnly) neither) qu)
  refine ⟨⟨non, small⟩, enter, ?_, ?_, id, fl, ?_⟩
  · intro x nx; have e := gap x; have t := extra x nx; have rv := mul_pos risk vp
    refine ⟨by nlinarith only [e, t, mul_nonneg rv.le (sq_nonneg (x - K))],⟨?_, ?_⟩⟩
    · intro eq; by_contra ne
      nlinarith only [e, eq, t, mul_pos rv (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  · rcases eq_or_lt_of_le non with eq|pos
    · rw [← eq]; ring
    · rw [form, form, id pos]; ring
  · intro x; rw [form]; dsimp [floor, V, C]; field_simp [risk.ne', qp.ne', qu.ne']; ring

end MathlibExt.GameTheory.IndexInsuranceBasisRisk
