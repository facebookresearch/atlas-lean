/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # The price of splitting a square-root lottery claim -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RootWeightEntrySplit
open Finset

/-- **Winning probability of a claimant with several orders.** In a unit-prize
lottery each order is weighted by the square root of its deposited credit. Write
$z_i$ for the nonnegative weights of one claimant's orders and $r>0$ for the
combined competing weight. The claimant wins if any of its orders wins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
actions. The credit and award rules are specified here. -/
def chance {I : Type*} [Fintype I] (z : I → ℝ) (r : ℝ) := (∑ i, z i) / ((∑ i, z i) + r)

/-- **Two equal orders set the price preventing every profitable lottery split.**
Normalize the claimant's credit to one unit. Charge $f$ per order beyond the first.
For every positive rival weight and every split into two or more nonnegative
orders the extra winning chance is at most the fee bill precisely when
$f≥(R-1)/(R+1)$, where $R$ is the positive fourth root of two. The bound is
attained with two equal deposits and rival weight $R$. Competing weight is measured
in units of the unsplit order's weight; the number of rival orders is arbitrary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
choice comparison. The fee and the sharp two-order test are derived here. -/
theorem deterrence (f : ℝ) :
    let R := Real.sqrt (Real.sqrt 2); let F := (R - 1) / (R + 1)
    (F≤f ↔ ∀ n : ℕ, 2≤n → ∀ z : Fin n → ℝ, (∀ i, 0≤z i) → (∑ i, (z i) ^ 2)=1 →
      ∀ r : ℝ, 0<r → chance z r - 1 / (1 + r)≤((n : ℝ) - 1) * f) ∧
      chance (fun _ : Fin 2 => Real.sqrt 2 / 2) R - 1 / (1 + R)=F := by
  intro R F
  have two := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have nn := Real.sqrt_nonneg (2 : ℝ); have rr : 0≤R := Real.sqrt_nonneg _
  have rt : R ^ 2=Real.sqrt 2 := Real.sq_sqrt nn
  have fourth : R ^ 4=2 := by nlinarith only [two, congrArg (fun x : ℝ => x ^ 2) rt]
  have big : 1<R := by
    by_contra! small; have h := mul_self_le_mul_self rr small
    nlinarith only [h, rt, two,
      mul_self_le_mul_self nn (show Real.sqrt 2≤1 by nlinarith only [h, rt])]
  have fp : 0<F := div_pos (sub_pos.mpr big) (by linarith)
  have fe : F * (R + 1)=R - 1 := div_mul_cancel₀ _ (by linarith)
  have unit : F * ((R ^ 2 + 1) * (R + 1) ^ 2)=1 := by
    calc
      _ = (F * (R + 1)) * ((R + 1) * (R ^ 2 + 1)) := by ring
      _ = 1 := by rw [fe]; nlinarith only [fourth]
  have upper (z r : ℝ) (bz : 1≤z) (rp : 0<r) :
      z ^ 2 / (z ^ 2 + r) - 1 / (1 + r)≤(z - 1) / (z + 1) := by
    have p₁ : 0<z ^ 2 + r := by positivity
    have p₂ : 0<1 + r := by linarith
    have p₃ : 0<z + 1 := by linarith
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr bz) (sq_nonneg (r - z))]
  have attained : chance (fun _ : Fin 2 => Real.sqrt 2 / 2) R - 1 / (1 + R)=F := by
    simp only [chance, Fin.sum_univ_two]
    rw [show Real.sqrt 2 / 2 + Real.sqrt 2 / 2=R ^ 2 by linarith]
    dsimp [F]; field_simp; ring
  refine ⟨⟨?_, ?_⟩, attained⟩
  · intro paid n many z nonneg budget r rp
    let A := ∑ i, z i; let y := Real.sqrt A
    have an : 0≤A := sum_nonneg (fun i _ => nonneg i)
    have yn : 0≤y := Real.sqrt_nonneg _; have ye : y ^ 2=A := Real.sq_sqrt an
    have count : (2 : ℝ)≤n := by exact_mod_cast many
    have bound : A ^ 2≤n := by
      have sq := sum_nonneg (s := (univ : Finset (Fin n)))
        (fun i _ => sq_nonneg ((n : ℝ) * z i - A))
      have expansion i : ((n : ℝ) * z i - A) ^ 2=
          (n : ℝ) ^ 2 * (z i) ^ 2 - (2 * (n : ℝ) * A) * z i + A ^ 2 := by ring
      simp_rw [expansion] at sq
      rw [sum_add_distrib, sum_sub_distrib,← mul_sum,← mul_sum, budget] at sq
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sq
      change _ - _ * A + _ ≥ 0 at sq
      by_contra! bad; nlinarith only [sq, mul_pos (show (0 : ℝ)<n by linarith) (sub_pos.mpr bad)]
    have c := mul_le_mul_of_nonneg_left paid (show 0≤(n : ℝ) - 1 by linarith)
    change A / (A + r) - 1 / (1 + r)≤_; apply le_trans _ c
    by_cases hi : 1≤y
    · have v := upper y r hi rp; rw [ye] at v; apply le_trans v
      rcases le_total y R with small|large
      · have cmp : (y - 1) / (y + 1)≤F := by
          dsimp [F]; apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith only [small]
        exact cmp.trans (by nlinarith only [mul_nonneg fp.le (show 0≤(n : ℝ) - 2 by linarith)])
      · have ys : R ^ 2≤y ^ 2 := by nlinarith only [mul_self_le_mul_self rr large]
        have yy : (R + 1) ^ 2≤(y + 1) ^ 2 := by nlinarith only [ys, large]
        have inc := mul_le_mul (add_le_add_right ys 1) yy (sq_nonneg _) (by positivity)
        have boost := mul_le_mul_of_nonneg_left inc fp.le
        have prod := mul_nonneg (sub_nonneg.mpr hi)
          (show 0≤F * ((y ^ 2 + 1) * (y + 1) ^ 2) - 1 by linarith only [boost, unit])
        apply (div_le_iff₀ (by linarith)).2
        have fac : F * (y - 1) * ((y ^ 2 + 1) * (y + 1) ^ 2)=F * (y + 1) * (A ^ 2 - 1) := by
          rw [← ye]; ring
        nlinarith only [prod, fac, mul_le_mul_of_nonneg_left bound
          (show 0≤F * (y + 1) by positivity)]
    · have small : A≤1 := by nlinarith only [ye, mul_self_le_mul_self yn (le_of_not_ge hi)]
      have v : A / (A + r)≤1 / (1 + r) := (div_le_div_iff₀ (by positivity) (by linarith)).2 (by
        nlinarith only [mul_le_mul_of_nonneg_right small rp.le])
      exact (sub_nonpos.mpr v).trans (mul_nonneg (by linarith) fp.le)
  · intro all
    have test := all 2 (by decide) (fun _ => Real.sqrt 2 / 2) (fun _ => by positivity)
      (by rw [Fin.sum_univ_two]; nlinarith only [two]) R (by linarith)
    rw [attained] at test; norm_num at test; exact test

end MathlibExt.GameTheory.RootWeightEntrySplit
