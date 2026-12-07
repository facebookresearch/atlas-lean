/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Subroutine
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for one iteration of SUBROUTINE: transported slack, feasibility, accounting

A concrete iteration with one buyer. The buyer has monopoly price `v = 2` and quantile `q = 1/50`;
below the monopoly price its CDF is `F(p) = p / (p + 2/49)` (the potential
`ln(1 + p (1 - F)/F) = ln(51/49)` is constant there, as for a regular buyer, Lemma 5), and
`F(2) = 49/50`. The support top is `u = ū = 2`, the continuum threshold `γ = 3`, the slack
`δ* = 1/20`, and DIMINISH lowers the potential by `∆ = 1/1000`; the new threshold is
`γ̄ = R⁻¹(R(3) + 1/1000) ∈ (2, 3)`.

* Positive: the new potential is `ln(51/49) - 1/1000` at every price of `(0, 2]`, the slack
  `R(γ̄) + Ψ̄(p) ≤ R(p) - 1/20` holds on `(1, 2]`, and (C2) holds at every price `p > 1`.
* Control: if the new CDF is not `1` above `ū` (value `1/2`), (C2) fails at `p = 4`.
* Accounting: two steps of size `1/1000` from potential `2/1000` give `R(γ₂) = R(3) + 2/1000`;
  stopping after one step leaves `R(γ₁) ≠ R(3) + 2/1000`.
* Iteration count: two steps then a retirement meet the bound `3 ≤ 2 + 1` with equality; a
  stalling sequence of four iterations breaks the bound, so the progress hypothesis is needed.
-/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (alaeiV_le)

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Subroutine

/-! ### The concrete iteration -/

/-- The buyer's CDF below and at the monopoly price `2`. -/
noncomputable def F (p : ℝ) : ℝ := p / (p + 2 / 49)

/-- DIMINISH by `1/1000` on `(0, 2]`; the new CDF is `1` above `ū = 2`. -/
noncomputable def F' (p : ℝ) : ℝ :=
  if p ≤ 2 then
    p * F p / (p * Real.exp (-(1 / 1000)) + (p - 1) * F p * (1 - Real.exp (-(1 / 1000))))
  else 1

/-- The new threshold. -/
noncomputable abbrev γb : ℝ := Rinv (R 3 + 1 / 1000)

theorem R_three_pos : 0 < R 3 := R_pos (by norm_num)
theorem R_γb : R γb = R 3 + 1 / 1000 := R_Rinv (by linarith [R_three_pos])
theorem one_lt_γb : 1 < γb := one_lt_Rinv (by linarith [R_three_pos])

theorem R_three_le : R 3 ≤ 3 / 8 := by
  have := alaeiV_le (show (1 : ℝ) < 3 by norm_num); norm_num at this; linarith

theorem half_le_R_two : 1 / 2 ≤ R 2 := by
  have := inv_le_R (show (1 : ℝ) < 2 by norm_num); norm_num at this ⊢; linarith

/-- `ū = 2 ≤ γ̄`: the new budget `R(3) + 1/1000` is below `R(2)`. -/
theorem two_le_γb : 2 ≤ γb := by
  by_contra h
  push Not at h
  have := strictAntiOn_R one_lt_γb (show (1 : ℝ) < 2 by norm_num) h
  linarith [R_γb, R_three_le, half_le_R_two]

theorem F_mem {p : ℝ} (hp : 0 < p) : 0 < F p ∧ F p ≤ 1 := by
  unfold F
  refine ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The potential of `F` is `ln(51/49)` at every positive price. -/
theorem pot_F {p : ℝ} (hp : 0 < p) : pricingPotential F p = Real.log (51 / 49) := by
  unfold pricingPotential F
  congr 1
  field_simp
  ring

theorem log_bounds : 1 / 1000 ≤ Real.log (51 / 49) ∧ Real.log (51 / 49) ≤ 2 / 49 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 51 / 49 by norm_num)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 51 / 49 by norm_num)
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- The slack before the step, on `(1, 2]`. -/
theorem slack_before : ∀ p ∈ Ioc 1 2,
    R 3 + ∑ _i ∈ (Finset.univ : Finset Unit), pricingPotential F p ≤ R p - 1 / 20 := by
  intro p hp
  have hRp : R 2 ≤ R p := strictAntiOn_R.antitoneOn hp.1 (show (1 : ℝ) < 2 by norm_num) hp.2
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [pot_F (by linarith [hp.1])]
  linarith [R_three_le, half_le_R_two, log_bounds.2]

theorem hF0 : ∀ p ∈ Ioc (0 : ℝ) 2, ∀ i ∈ (Finset.univ : Finset Unit), 0 < F p :=
  fun _ hp _ _ => (F_mem hp.1).1
theorem hF1 : ∀ p ∈ Ioc (0 : ℝ) 2, ∀ i ∈ (Finset.univ : Finset Unit), F p ≤ 1 :=
  fun _ hp _ _ => (F_mem hp.1).2
theorem hΔ : ∀ p ∈ Ioc (0 : ℝ) 2, ∀ i ∈ (Finset.univ : Finset Unit),
    (fun _ : Unit => (1 : ℝ) / 1000) i ≤ pricingPotential F p :=
  fun _ hp _ _ => by rw [pot_F hp.1]; exact log_bounds.1
theorem hF' : ∀ p ∈ Ioc (0 : ℝ) 2, ∀ i ∈ (Finset.univ : Finset Unit), F' p =
    p * F p / (p * Real.exp (-((fun _ : Unit => (1 : ℝ) / 1000) i)) +
      (p - 1) * F p * (1 - Real.exp (-((fun _ : Unit => (1 : ℝ) / 1000) i)))) :=
  fun _ hp _ _ => by simp only [F', hp.2, ↓reduceIte]

/-! ### Positive cases -/

/-- **The distribution step:** the new potential is `ln(51/49) - 1/1000` on `(0, 2]`. -/
example {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 2) :
    pricingPotential F' p = Real.log (51 / 49) - 1 / 1000 := by
  have h := sum_pricingPotential_diminish (Finset.univ : Finset Unit) (F := fun _ => F)
    (F' := fun _ => F') (Δ := fun _ => 1 / 1000) hp.1 (hF0 p hp) (hF1 p hp) (hΔ p hp) (hF' p hp)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [h, pot_F hp.1]

/-- **Transported slack** on `(1, ū] = (1, 2]` with the new threshold. -/
theorem slack_after : ∀ p ∈ Ioc 1 2,
    R γb + ∑ _i ∈ (Finset.univ : Finset Unit), pricingPotential F' p ≤ R p - 1 / 20 :=
  diminish_slack_of_values (Finset.univ : Finset Unit) (F := fun _ => F) (F' := fun _ => F')
    (Δ := fun _ => 1 / 1000) R_γb (by simp) le_rfl hF0 hF1 hΔ hF' slack_before

/-- **(C2) after the step** at every price `p > 1`. -/
theorem feasible_after {p : ℝ} (hp : 1 < p) :
    R (max p γb) + ∑ _i ∈ (Finset.univ : Finset Unit), pricingPotential F' p ≤ R p :=
  diminish_feasible_of_values (Finset.univ : Finset Unit) (F := fun _ => F) (F' := fun _ => F')
    (Δ := fun _ => 1 / 1000) R_γb (by simp) le_rfl (by norm_num) hF0 hF1 hΔ hF' slack_before
    two_le_γb (fun q hq _ _ => by simp only [F', not_le.2 hq, ↓reduceIte]) hp

/-! ### Control: the new CDF must be `1` above `ū` -/

-- With the value `1/2` above `2`, the new potential at `4` is `ln 5 > 0` and (C2) fails there.
example : ¬ (R (max 4 γb) + pricingPotential (fun p => if p ≤ 2 then F' p else 1 / 2) 4 ≤ R 4) := by
  have hγ : γb ≤ 4 := by
    by_contra h; push Not at h
    have := strictAntiOn_R (show (1 : ℝ) < 4 by norm_num) one_lt_γb h
    have h43 := strictAntiOn_R (show (1 : ℝ) < 3 by norm_num) (show (1 : ℝ) < 4 by norm_num)
      (show (3 : ℝ) < 4 by norm_num)
    linarith [R_γb]
  rw [max_eq_left hγ]
  have : pricingPotential (fun p => if p ≤ 2 then F' p else 1 / 2) 4 = Real.log 5 := by
    norm_num [pricingPotential]
  rw [this, not_le]
  linarith [Real.log_pos (show (1 : ℝ) < 5 by norm_num)]

/-! ### Lemma 17 over a concrete sequence -/

/-- Budgets after `k` steps of `1/1000`. -/
noncomputable def γseq (k : ℕ) : ℝ := Rinv (R 3 + k / 1000)
/-- Potentials `2/1000, 1/1000, 0`. -/
noncomputable def Ψseq (k : ℕ) : ℝ := (2 - k) / 1000

theorem R_γseq (k : ℕ) : R (γseq k) = R 3 + k / 1000 :=
  R_Rinv (by have := R_three_pos; positivity)

-- **Accounting:** `R(γ₂) = R(3) + 2/1000`, and `γ₀ = 3`.
example : R (γseq 2) = R (γseq 0) + Ψseq 0 ∧ γseq 0 = 3 := by
  refine ⟨R_output_eq (fun k hk => ?_) (by norm_num [Ψseq]), ?_⟩
  · rw [R_γseq, R_γseq, Ψseq, Ψseq]; push_cast; ring
  · simp [γseq, Rinv_R (show (1 : ℝ) < 3 by norm_num)]

-- **Control:** after one step the potential `1/1000` is left and `R(γ₁) ≠ R(3) + 2/1000`.
example : R (γseq 1) ≠ R (γseq 0) + Ψseq 0 := by
  rw [R_γseq, R_γseq, Ψseq]; norm_num

-- **Iteration count:** two steps of `1/1000` then a retirement: `3 ≤ (2/1000)/(1/1000) + 1`,
-- with equality.
example : ((3 : ℕ) : ℝ) ≤ (fun k : ℕ => (2 - min k 2 : ℝ) / 1000) 0 / (1 / 1000) +
    ((fun k : ℕ => if k < 3 then 1 else 0) 0 : ℕ) ∧
    (fun k : ℕ => (2 - min k 2 : ℝ) / 1000) 0 / (1 / 1000) +
      ((fun k : ℕ => if k < 3 then 1 else 0) 0 : ℕ) = 3 := by
  refine ⟨iterations_le (f := fun k : ℕ => (2 - min k 2 : ℝ) / 1000)
    (c := fun k : ℕ => if k < 3 then 1 else 0) (by norm_num) (by norm_num)
    (fun k hk => ?_) (fun k hk => ?_), by norm_num⟩
  · interval_cases k <;> norm_num
  · interval_cases k <;> norm_num

-- **Control:** a stalling sequence (constant potential and count) runs four iterations past the
-- bound `2 + 1`; only the progress hypothesis fails.
example : ¬ ((4 : ℝ) ≤ (2 / 1000) / (1 / 1000) + 1) ∧
    (∀ k < 4, (fun _ : ℕ => (2 : ℝ) / 1000) (k + 1) ≤ (fun _ : ℕ => (2 : ℝ) / 1000) k ∧
      (fun _ : ℕ => 1) (k + 1) ≤ (fun _ : ℕ => 1) k) ∧
    ¬ (∀ k < 4, (fun _ : ℕ => (2 : ℝ) / 1000) (k + 1) ≤ (fun _ : ℕ => (2 : ℝ) / 1000) k - 1 / 1000 ∨
      (fun _ : ℕ => 1) (k + 1) < (fun _ : ℕ => 1) k) := by
  refine ⟨by norm_num, fun _ _ => ⟨le_rfl, le_rfl⟩, fun h => ?_⟩
  rcases h 0 (by norm_num) with h | h <;> norm_num at h

-- Outside the algorithm: at price one, a negative offset changes the pointwise CDF value
-- from 1 to 1/2, so the potential rises from 0 to log 2.
example : pricingPotential (fun _ : ℝ => (1 / 2 : ℝ)) 1 = Real.log 2 ∧
    pricingPotential (fun _ : ℝ => (1 : ℝ)) 1 <
      pricingPotential (fun _ : ℝ => (1 / 2 : ℝ)) 1 := by
  have hzero : pricingPotential (fun _ : ℝ => (1 : ℝ)) 1 = 0 := by norm_num [pricingPotential]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := sum_pricingPotential_diminish (Finset.univ : Finset Unit)
    (F := fun _ _ => (1 : ℝ)) (F' := fun _ _ => (1 / 2 : ℝ)) (Δ := fun _ => -Real.log 2)
    (p := 1) (by norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intro i _; rw [hzero]; linarith)
    (by intro i _; simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)])
  simp only [Finset.univ_unique, Finset.sum_singleton, hzero, sub_neg_eq_add, zero_add] at h
  exact ⟨h, by rw [hzero, h]; exact hlog⟩

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.Subroutine
