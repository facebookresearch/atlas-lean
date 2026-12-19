/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Increasing an all-pay bid ceiling spreads equilibrium spending -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AllPayCapSpread

/-- **Expected bid expenditure above a nonnegative strike.** Two contestants value the
single prize at $v$; both pay their own bid and ties split the prize. For a ceiling $k$
strictly between $v/2$ and $v$, put $a=2k-v$. The bid distribution has density $1/v$
on $[0,a]$ and its remaining mass $(v-a)/v$ at $k$. This is the expectation of the
positive part of bid minus strike $z$: the continuous part contributes a triangular
area and the cap atom contributes its mass times the excess. At zero it is the mean bid.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
deviations. The capped bid law and expenditure measure are defined here. -/
def excess (v k z : ℝ) := let a := 2 * k - v
  ((max 0 (a - z)) ^ 2 + 2 * (v - a) * max 0 (k - z)) / (2 * v)

/-- **Lifting an interior ceiling raises upper-tail costs but leaves mean bids unchanged.**
Fix equal prize value $v>0$ and two caps $v/2<c<d<v$. For either cap the displayed
bid law is a symmetric mixed equilibrium: every legal pure bid earns at most zero
against it, with equality exactly on the low interval and at the cap. Each mean is
$v/2$. At every nonnegative strike expected excess expenditure under $c$ is at most
that under $d$; for every strike in $[c,d)$ the comparison is strict. This distinguishes
upper-tail exposure even though expected aggregate spending equals the full prize for
both ceilings. Neither conclusion assumes that the uncapped game has the same strategy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares deviations.
The capped equilibrium and the expenditure order are proved here. -/
theorem exposure (v c d : ℝ) (prize : 0 < v) (low : v / 2 < c) (rise : c < d) (high : d < v) :
    let net := fun k b : ℝ => let a := 2 * k - v
      v * (min b a / v + (if b=k then (v - a) / (2 * v) else 0)) - b
    (∀ k ∈ [c, d],∀ b ∈ Set.Icc 0 k, net k b ≤ 0 ∧ (net k b=0 ↔ b≤2 * k - v ∨ b=k)) ∧
      excess v c 0=v / 2 ∧ excess v d 0=v / 2 ∧
      (∀ z≥0, excess v c z ≤ excess v d z) ∧ ∀ z ∈ Set.Ico c d, excess v c z < excess v d z := by
  intro net
  have best k (l : v / 2<k) (h : k<v) b : net k b ≤ 0 ∧ (net k b=0 ↔ b≤2 * k - v ∨ b=k) := by
    have ak : 2 * k - v<k := by linarith
    by_cases tie : b=k
    · subst b; dsimp [net]; rw [min_eq_right ak.le]; simp only [ite_true, or_true, iff_true]
      have z : v * ((2 * k - v) / v + (v - (2 * k - v)) / (2 * v)) - k=0 := by field_simp; ring
      simp [z]
    · dsimp [net]; rw [ite_eq_right tie, add_zero,
        show v * (min b (2 * k - v) / v)=min b (2 * k - v) by field_simp]
      by_cases win : b≤2 * k - v
      · rw [min_eq_left win]; simp [win]
      · have lt := lt_of_not_ge win; rw [min_eq_right lt.le]
        exact ⟨sub_nonpos.mpr lt.le, fun e => (lt.ne (sub_eq_zero.mp e)).elim,
          fun h => (h.elim win tie).elim⟩
  have mean k (l : v / 2<k) (h : k<v) : excess v k 0=v / 2 := by
    dsimp [excess]; rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    field_simp; ring
  have den : 0<2 * v := by linarith
  have zero k (h : k<v) z (cut : k≤z) : excess v k z=0 := by
    dsimp [excess]; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have nonneg k (h : k<v) z : 0 ≤ excess v k z := by
    apply div_nonneg _ den.le
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (le_max_left ..))
  refine ⟨?_, mean c low (rise.trans high), mean d (low.trans rise) high, ?_, ?_⟩
  · intro k hk b _; rcases List.mem_cons.mp hk with e|hk
    · subst k; exact best _ low (rise.trans high) _
    · have e : k=d := by simpa using hk
      subst k; exact best _ (low.trans rise) high _
  · intro z _; by_cases upper : c≤z
    · rw [zero c (rise.trans high) z upper]; exact nonneg _ high _
    · dsimp [excess]; apply div_le_div_of_nonneg_right _ den.le
      rw [max_eq_right (show 0≤c - z by linarith), max_eq_right (show 0≤d - z by linarith)]
      rcases le_total z (2 * c - v) with a|a
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; apply le_of_eq; ring
      · rw [max_eq_left (by linarith only [a])]; rcases le_total z (2 * d - v) with b|b
        · rw [max_eq_right (by linarith only [b])]; nlinarith only [sq_nonneg (z - (2 * c - v))]
        · rw [max_eq_left (by linarith only [b])]
          nlinarith only [mul_nonneg (sub_nonneg.mpr rise.le)
            (show 0≤v + z - c - d by linarith only [b, rise])]
  · intro z hz; rw [zero c (rise.trans high) z hz.1]; apply div_pos _ den
    have a : 0<max 0 (d - z) := lt_of_lt_of_le (sub_pos.mpr hz.2) (le_max_right ..)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) a)

end MathlibExt.GameTheory.AllPayCapSpread
