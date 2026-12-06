/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Theorem

/-! # The upper bound `SPM ≤ C* · AP`: client checks

End to end on concrete triangular lists and for arbitrary regular environments.

* One buyer with the deterministic value `1` (anonymous revenue at most `1`), and the buyer
  `TRI(2, 1/4)` at the scale `A = 1/2`, the maximum of its anonymous revenue formula.
  This formula is `2x/(3x + 2)` on `[0, 2]` and zero above `2`.
* `constraintsFrom_zero` on `[TRI(2, 1/4)]`, whose hypothesis `1 - x⁻² ≤ triProd` holds with
  equality at `x = 2`; it yields (C3.2): `log (5/3) ≤ R 2 = log (16/9)`.
* One step of the induction on that buyer from the initial state `W = acc = 0`, `P = 1`:
  `step_bound` gives `W = log (5/3)`, `acc = 1/4`, `P = 3/4`, with a tight value `y ≥ 2`. The
  accumulator is the excess `(v - 1) q P = 1/4`; offering `2` earns `v q P = 1/2`; the
  no-sale probability is `3/4`.
* The excess formula depends on the order of the list.
* False variants: the initial case needs `P ≤ 1` and `acc = 0`, and (C3.2) fails for
  `TRI(2, 1/2)`. The invariant does not bound `P` from below. -/

open MeasureTheory Set Real
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Theorem

example : seqRevenueList [((1 : ℝ), (1 : ℝ))] ≤ cStar := by
  refine triangular_seqRevenue_le (fun a ha => ?_) fun x hx => ?_
  · simp only [List.mem_singleton] at ha; subst ha; norm_num
  · unfold triAP triProd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rcases le_or_gt x 1 with h | h
    · rw [triRefuse_of_le hx h]; norm_num; linarith
    · rw [triRefuse_of_lt zero_le_one h]; norm_num

example {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) (hμ : ∀ i, IsRegularLaw (μ i))
    (order : List ι) (hnd : order.Nodup) (price : ι → ℝ) (hp : ∀ i, 0 ≤ price i) (A : ℝ)
    (hAP : ∀ x, 0 ≤ x → anonymousRevenue μ x ≤ A) :
    seqRevenue μ order price ≤ cStar * A :=
  seqRevenue_le_cStar_mul hμ hnd hp hAP

/-! ### The buyer `TRI(2, 1/4)` at the scale `A = 1/2` -/

lemma triAP_two_quarter_le {x : ℝ} (hx : 0 ≤ x) : triAP [((2 : ℝ), (1 / 4 : ℝ))] x ≤ 1 / 2 := by
  unfold triAP triProd
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rcases hx.eq_or_lt with rfl | hx0
  · norm_num
  rcases le_or_gt x 2 with h | h
  · rw [triRefuse_of_le hx0 h]
    have hd : 0 < 3 * x + 2 := by linarith
    have e : x * (1 - (1 - 1 / 4) * x / ((1 - 1 / 4) * x + 2 * (1 / 4))) = 2 * x / (3 * x + 2) := by
      field_simp; ring
    rw [e, div_le_iff₀ hd]
    linarith
  · rw [triRefuse_of_lt (by norm_num) h]; norm_num

example : triAP [((2 : ℝ), (1 / 4 : ℝ))] 2 = 1 / 2 := by
  unfold triAP triProd
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [triRefuse_self (by norm_num)]; norm_num

example : seqRevenueList [((2 : ℝ), (1 / 4 : ℝ))] ≤ cStar * (1 / 2) :=
  triangular_seqRevenue_le_mul
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; norm_num) (by norm_num)
    fun x hx => triAP_two_quarter_le hx

/-! ### `constraintsFrom_zero` on `[TRI(2, 1/4)]` -/

lemma triProd_two_quarter_ge {x : ℝ} (hx : 1 < x) :
    1 - (x ^ 2)⁻¹ ≤ triProd [((2 : ℝ), (1 / 4 : ℝ))] x := by
  unfold triProd
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rcases le_or_gt x 2 with h | h
  · rw [triRefuse_of_le (by linarith) h]
    have e1 : (1 : ℝ) - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
    have e2 : (1 - 1 / 4) * x / ((1 - 1 / 4) * x + 2 * (1 / 4)) = 3 * x / (3 * x + 2) := by
      field_simp; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x + 1) (by linarith : (0 : ℝ) ≤ 2 - x)]
  · rw [triRefuse_of_lt (by norm_num) h]
    have : 0 < (x ^ 2)⁻¹ := by positivity
    linarith

lemma constraintsFrom_two_quarter : ConstraintsFrom 0 [((2 : ℝ), (1 / 4 : ℝ))] :=
  constraintsFrom_zero (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; norm_num)
    (List.pairwise_singleton _ _)
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; norm_num)
    (fun _ hx => triProd_two_quarter_ge hx)

/-! ### One step of the induction -/

lemma wgt_two_quarter : wgt ((2 : ℝ), (1 / 4 : ℝ)) = log (5 / 3) := by
  unfold wgt; norm_num

lemma Rgap_two : Rgap 2 = log (16 / 9) := by
  have h1 : (1 : ℝ) - ((2 : ℝ) ^ 2)⁻¹ = (4 / 3)⁻¹ := by norm_num
  have h2 : (16 / 9 : ℝ) = (4 / 3) ^ 2 := by norm_num
  rw [Rgap, h1, Real.log_inv, h2, Real.log_pow]
  push_cast; ring

/-- (C3.2) for `TRI(2, 1/4)` from `W = 0`, obtained from `constraintsFrom_zero`. -/
lemma constraint_two_quarter : 0 + wgt ((2 : ℝ), (1 / 4 : ℝ)) ≤ Rgap 2 := by
  have h := constraintsFrom_two_quarter
  simp only [ConstraintsFrom] at h
  exact h.1

/-- The same inequality, numerically: `log (5/3) ≤ log (16/9)`. -/
example : log (5 / 3) ≤ log (16 / 9) := by
  have h := constraint_two_quarter
  rwa [zero_add, wgt_two_quarter, Rgap_two] at h

/-- `step_bound` from the initial case `W = acc = 0`, `P = 1`. -/
lemma step_two_quarter : GapInv (log (5 / 3)) (1 / 4) (3 / 4) := by
  have h := step_bound (W := 0) (acc := 0) (P := 1) (Or.inl ⟨rfl, rfl, le_rfl⟩) zero_le_one le_rfl
    (a := ((2 : ℝ), (1 / 4 : ℝ))) (by norm_num) (by norm_num) (by norm_num) constraint_two_quarter
  dsimp only at h
  rw [zero_add, wgt_two_quarter,
    show (0 : ℝ) + (2 - 1) * (1 / 4) * 1 = 1 / 4 by norm_num,
    show (1 : ℝ) * (1 - 1 / 4) = 3 / 4 by norm_num] at h
  exact h

/-- The new state is in the second case: there is a tight value `y ≥ 2` with `R y = log (5/3)`,
and `acc ≤ Φ y`, `P ≤ e^{-Q y}` read `1/4 ≤ Φ y` and `3/4 ≤ e^{-Q y}`. -/
example : ∃ y, 2 ≤ y ∧ Rgap y = log (5 / 3) ∧ 1 / 4 ≤ potential y ∧ 3 / 4 ≤ exp (-Q y) := by
  rcases step_two_quarter with ⟨h0, -, -⟩ | ⟨y, hy, hR, hacc, hP⟩
  · exact absurd h0 (Real.log_pos (by norm_num)).ne'
  refine ⟨y, ?_, hR, hacc, hP⟩
  by_contra h
  push Not at h
  have := strictAntiOn_Rgap (mem_Ioi.2 hy) (mem_Ioi.2 (by norm_num : (1 : ℝ) < 2)) h
  rw [hR, Rgap_two] at this
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 5 / 3) (by norm_num : (5 / 3 : ℝ) ≤ 16 / 9)]

/-- The accounting of the same buyer: the payment formula of posting `2` is `1/2`, the excess is
`1/4`, and their difference is the acceptance probability `q P = 1/4`. -/
example : seqRevenueList [((2 : ℝ), (1 / 4 : ℝ))] = 1 / 2 ∧
    excess [((2 : ℝ), (1 / 4 : ℝ))] = 1 / 4 ∧
    (2 : ℝ) * (1 / 4) * 1 - (2 - 1) * (1 / 4) * 1 = 1 / 4 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> simp [seqRevenueList, excess] <;> norm_num

/-- The payment `1/2` is within the deterministic unit plus the excess. -/
example : seqRevenueList [((2 : ℝ), (1 / 4 : ℝ))] ≤ 1 + 1 / 4 := by
  have h := seqRevenueList_le_one_add_excess (L := [((2 : ℝ), (1 / 4 : ℝ))])
    (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; norm_num)
  have hk : [((2 : ℝ), (1 / 4 : ℝ))].filter Keep = [((2 : ℝ), (1 / 4 : ℝ))] := by
    simp [Keep]
  have he : excess [((2 : ℝ), (1 / 4 : ℝ))] = 1 / 4 := by simp [excess]; norm_num
  rw [hk, he] at h
  exact h

/-- The excess formula depends on the order: `5/8` for `[(2, 1/4), (3, 1/4)]` and `11/16` for
the source's decreasing order `[(3, 1/4), (2, 1/4)]`. -/
example : excess [((2 : ℝ), (1 / 4 : ℝ)), (3, 1 / 4)] = 5 / 8 ∧
    excess [((3 : ℝ), (1 / 4 : ℝ)), (2, 1 / 4)] = 11 / 16 := by
  constructor <;> simp [excess] <;> norm_num

-- The numeric weight at top zero need not be its law's own-price acceptance probability.
-- With ties buying, a deterministic zero accepts zero, so the second offer is never reached.
example : seqRevenueList [(0, 0), (2, 1)] = 2 ∧
    seqRevenue (fun i : Fin 2 => Measure.dirac (if i = 0 then (0 : ℝ) else 2))
      [0, 1] (fun i => if i = 0 then 0 else 2) = 0 := by
  constructor
  · norm_num [seqRevenueList]
  · have h : acceptProb (Measure.dirac (0 : ℝ)) 0 = 1 := by
      simp [acceptProb, measureReal_def]
    simp [seqRevenue, seqRevenueList, h]

-- The scaled bound is attained at the top, not by continuing its interior formula above it.
example : triAP [(2, 1 / 4)] 3 = 0 := by
  simp [triAP, triProd, triRefuse]
  norm_num

-- At the top the refusal constraint is tight, while the logarithmic relaxation is slack.
example : triProd [(2, 1 / 4)] 2 = 1 - ((2 : ℝ) ^ 2)⁻¹ ∧
    wgt (2, 1 / 4) < Rgap 2 := by
  constructor
  · norm_num [triProd, triRefuse]
  · rw [wgt_two_quarter, Rgap_two]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-! ### False variants -/

/-- The invariant bounds `P` only from above: `P = -2` is allowed in the initial case, and
`step_bound` assumes `P ≥ 0` separately. -/
example : GapInv 0 0 (-2) := Or.inl ⟨rfl, rfl, by norm_num⟩

/-- The initial case needs `P ≤ 1`, and at `W = 0` the case with `y > 1` is impossible. -/
example : ¬ GapInv 0 0 2 := by
  rintro (⟨-, -, h⟩ | ⟨y, hy, hR, -, -⟩)
  · norm_num at h
  · linarith [Rgap_pos hy]

/-- At `W = 0` the accumulator must be `0`. -/
example : ¬ GapInv 0 (1 / 4) 1 := by
  rintro (⟨-, h, -⟩ | ⟨y, hy, hR, -, -⟩)
  · norm_num at h
  · linarith [Rgap_pos hy]

/-- (C3.2) is a hypothesis, not automatic: `TRI(2, 1/2)` has weight `log 3 > log (16/9)`. -/
example : ¬ 0 + wgt ((2 : ℝ), (1 / 2 : ℝ)) ≤ Rgap 2 := by
  rw [zero_add, Rgap_two, show wgt ((2 : ℝ), (1 / 2 : ℝ)) = log 3 by unfold wgt; norm_num, not_le]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end MathlibExtTest.SequentialAnonymousGap.Theorem
