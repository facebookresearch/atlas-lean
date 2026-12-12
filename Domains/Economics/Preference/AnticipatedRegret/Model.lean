/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LotteryMenu
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sarver's normalized model of anticipated regret -/

open MeasureTheory Set
open MathlibExt.Economics.LotteryMenu MathlibExt.Economics.MenuSupportFunctionsWanted

@[expose] public section

namespace Domains.Economics.AnticipatedRegret

/-- Sarver's parameters: a Borel probability on normalized utility vectors and a
nonnegative coefficient on foregone utility.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §2.1. -/
structure Representation (Z : Type*) [Fintype Z] where
  μ : Measure (tangentSphere Z)
  probability : IsProbabilityMeasure μ
  K : ℝ
  nonneg : 0 ≤ K

attribute [instance] Representation.probability

variable {Z : Type*} [Fintype Z]

/-- The vector of expected utility in each prize, before subtracting any regret.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eqs. (6) and (8). -/
noncomputable def meanUtility (R : Representation Z) (z : Z) : ℝ :=
  ∫ u : tangentSphere Z, u.val z ∂R.μ

/-- Commitment utility is the expected utility of the specified lottery; it is the
value of commitment to that lottery alone.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (6). -/
noncomputable def commitment (R : Representation Z) (p : Z → ℝ) : ℝ :=
  ∫ u : tangentSphere Z, payoff u.val p ∂R.μ

/-- Anticipated regret for a particular choice, integrated over the unknown taste.
The comparison is to the best lottery in the menu for the realized taste.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (7). -/
noncomputable def choiceRegret (R : Representation Z) (A : Menu Z) (p : Z → ℝ) : ℝ :=
  ∫ u : tangentSphere Z, R.K * (supportFunction Z A.carrier u.val - payoff u.val p) ∂R.μ

/-- Minimal expected regret in the menu. The infimum is attained.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (7). -/
noncomputable def regret (R : Representation Z) (A : Menu Z) : ℝ :=
  sInf (choiceRegret R A '' A.carrier)

/-- Menu utility is the maximum of expected utility net of anticipated regret.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x),
§2.1, Eqs. (2)–(3) (p. 268). -/
noncomputable def value (R : Representation Z) (A : Menu Z) : ℝ :=
  sSup ((fun p => ∫ u : tangentSphere Z,
    (payoff u.val p - R.K * (supportFunction Z A.carrier u.val - payoff u.val p))
      ∂R.μ) '' A.carrier)

/-- Expected flexibility is the integral of the statewise support value, without
the regret coefficient.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.1, Eq. (4). -/
noncomputable def flexibility (R : Representation Z) (A : Menu Z) : ℝ :=
  ∫ u : tangentSphere Z, supportFunction Z A.carrier u.val ∂R.μ

private theorem normalized_abs_le (u : tangentSphere Z) (i : Z) : |u.val i| ≤ 1 := by
  have hs := Finset.single_le_sum (s := (Finset.univ : Finset Z))
    (f := fun j => u.val j ^ 2) (fun j _ => sq_nonneg (u.val j)) (Finset.mem_univ i)
  rw [u.property.2] at hs
  have habs := abs_mul_abs_self (u.val i)
  nlinarith [abs_nonneg (u.val i)]

private theorem integrable_coord (R : Representation Z) (i : Z) :
    Integrable (fun u : tangentSphere Z => u.val i) R.μ := by
  have h : Continuous (fun u : tangentSphere Z => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact Integrable.of_bound h.measurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using normalized_abs_le u i)

private theorem integrable_payoff (R : Representation Z) (p : Z → ℝ) :
    Integrable (fun u : tangentSphere Z => payoff u.val p) R.μ := by
  unfold payoff
  exact integrable_finsetSum _ fun i _ => (integrable_coord R i).mul_const (p i)

private theorem payoff_bound (u : tangentSphere Z) {p : Z → ℝ} (hp : p ∈ lotterySimplex Z) :
    |payoff u.val p| ≤ 1 := by
  calc
    |payoff u.val p| ≤ ∑ i, |u.val i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hp.1 i)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (normalized_abs_le u i) (hp.1 i)
    _ = 1 := hp.2

private theorem integrable_support (R : Representation Z) (A : Menu Z) :
    Integrable (fun u : tangentSphere Z => supportFunction Z A.carrier u.val) R.μ := by
  have h : Continuous (fun u : tangentSphere Z => supportFunction Z A.carrier u.val) :=
    (support_continuous A).comp continuous_subtype_val
  apply Integrable.of_bound h.measurable.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun u => by
    obtain ⟨p, hp, he, _⟩ := support_attained A u.val
    rw [Real.norm_eq_abs, he]
    exact payoff_bound u (A.subset_simplex hp)

/-- Integration commutes with the finite lottery payoff, giving a linear commitment value.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (6). -/
theorem commitment_eq_payoff (R : Representation Z) (p : Z → ℝ) :
    commitment R p = payoff (meanUtility R) p := by
  unfold commitment payoff meanUtility
  rw [integral_finsetSum _ (fun i _ => (integrable_coord R i).mul_const (p i))]
  simp only [integral_mul_const]

/-- The commitment vector inherits the mean-zero normalization of every taste.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (8). -/
theorem sum_meanUtility (R : Representation Z) : ∑ z, meanUtility R z = 0 := by
  unfold meanUtility
  rw [← integral_finsetSum _ (fun i _ => integrable_coord R i)]
  simp only [fun u : tangentSphere Z => u.property.1, integral_zero]

/-- Commitment to the uniform lottery gives zero and fixes the additive intercept.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, footnote 10. -/
theorem commitment_uniform (R : Representation Z) : commitment R (uniformLottery Z) = 0 := by
  rw [commitment_eq_payoff]
  unfold payoff uniformLottery
  rw [← Finset.sum_mul, sum_meanUtility, zero_mul]

/-- The choice penalty is the difference between expected flexibility and the
commitment value, times the common nonnegative coefficient.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Eq. (7). -/
theorem choiceRegret_eq (R : Representation Z) (A : Menu Z) (p : Z → ℝ) :
    choiceRegret R A p = R.K * (flexibility R A - commitment R p) := by
  unfold choiceRegret flexibility commitment
  rw [integral_const_mul, integral_sub (integrable_support R A) (integrable_payoff R p)]

private theorem score_eq (R : Representation Z) (A : Menu Z) (p : Z → ℝ) :
    (∫ u : tangentSphere Z,
      (payoff u.val p - R.K * (supportFunction Z A.carrier u.val - payoff u.val p)) ∂R.μ) =
    (1 + R.K) * commitment R p - R.K * flexibility R A := by
  have hsub : Integrable (fun u : tangentSphere Z =>
      supportFunction Z A.carrier u.val - payoff u.val p) R.μ :=
    (integrable_support R A).sub (integrable_payoff R p)
  rw [integral_sub (integrable_payoff R p) (hsub.const_mul R.K)]
  change commitment R p - choiceRegret R A p = _
  rw [choiceRegret_eq]
  ring

/-- The minimum expected penalty is reached at a commitment maximizer, even when the
coefficient is zero.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Eq. (7) and §3.2. -/
theorem regret_eq (R : Representation Z) (A : Menu Z) :
    regret R A = R.K * (flexibility R A - supportFunction Z A.carrier (meanUtility R)) := by
  obtain ⟨p, hp, he, hmax⟩ := support_attained A (meanUtility R)
  have hmin : IsLeast (choiceRegret R A '' A.carrier) (choiceRegret R A p) := by
    refine ⟨mem_image_of_mem _ hp, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [choiceRegret_eq, choiceRegret_eq, commitment_eq_payoff, commitment_eq_payoff]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hmax q hq) _) R.nonneg
  rw [regret, hmin.csInf_eq, choiceRegret_eq, commitment_eq_payoff, he]

/-- Menu utility is the best commitment value minus the minimum expected regret.
The same lottery attains both optima; this is not true of arbitrary two objectives.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, following Eq. (7). -/
theorem value_eq (R : Representation Z) (A : Menu Z) :
    value R A = supportFunction Z A.carrier (meanUtility R) - regret R A := by
  let F : (Z → ℝ) → ℝ := fun p => ∫ u : tangentSphere Z,
    (payoff u.val p - R.K * (supportFunction Z A.carrier u.val - payoff u.val p)) ∂R.μ
  obtain ⟨p, hp, he, hmax⟩ := support_attained A (meanUtility R)
  have hgreat : IsGreatest (F '' A.carrier) (F p) := by
    refine ⟨mem_image_of_mem _ hp, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    unfold F
    rw [score_eq, score_eq, commitment_eq_payoff, commitment_eq_payoff]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (hmax q hq) (by linarith [R.nonneg])) _
  change sSup (F '' A.carrier) = _
  rw [hgreat.csSup_eq]
  unfold F
  rw [score_eq, commitment_eq_payoff, regret_eq, he]
  ring

/-- A singleton has no foregone alternative, so its value is its commitment utility.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), §3.2, Eq. (6). -/
theorem value_singleton (R : Representation Z) (p : Z → ℝ) (hp : p ∈ lotterySimplex Z) :
    value R (singleton p hp) = commitment R p := by
  rw [value_eq, regret_eq]
  have hf : flexibility R (singleton p hp) = commitment R p := by
    unfold flexibility commitment
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => support_singleton u.val p)
  rw [hf, commitment_eq_payoff]
  change supportFunction Z {p} (meanUtility R) -
    R.K * (payoff (meanUtility R) p - supportFunction Z {p} (meanUtility R)) = _
  rw [support_singleton, sub_self, mul_zero, sub_zero]

/-- The value of a menu preserves probability mixtures of menus.

Source: T. Sarver, [*Anticipating regret*](https://doi.org/10.1111/j.1468-0262.2008.00834.x), Lemma 1 and Theorem 3, footnote 9.

The rearranged expression is affine in both support terms; the signed measure is not needed. -/
theorem value_mix (R : Representation Z) (A B : Menu Z) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    value R (mix A B t h₀ h₁) = t * value R A + (1-t) * value R B := by
  have hf : flexibility R (mix A B t h₀ h₁) =
      t * flexibility R A + (1-t) * flexibility R B := by
    unfold flexibility
    simp_rw [support_mix A B t h₀ h₁]
    rw [integral_add ((integrable_support R A).const_mul t)
      ((integrable_support R B).const_mul (1-t)), integral_const_mul, integral_const_mul]
  simp only [value_eq, regret_eq]
  rw [hf, support_mix]
  ring

end Domains.Economics.AnticipatedRegret
