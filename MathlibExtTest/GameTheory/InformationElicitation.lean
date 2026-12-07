/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.BrierLoss
public import MathlibExt.GameTheory.ProperScoringEReal
public import MathlibExt.GameTheory.DeterministicCalibration
public import MathlibExt.GameTheory.LMSRMarket
public import MathlibExt.GameTheory.PeerPrediction.Mechanism
public import MathlibExt.GameTheory.BayesianTruthSerum

/-!
# Exercises in information elicitation

These problems distinguish a subjective incentive, a settlement rule and a frequency computed
from observations. They use ordinary client imports rather than private proof helpers.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.InformationElicitation

open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.LMSR
open MathlibExt.GameTheory.DeterministicCalibration
open scoped BigOperators

/-- Adding a constant normal to the simplex changes no supporting-plane prediction. Thus a
supporting vector in ambient coordinates need not be unique, even in the relative interior. -/
theorem simplex_normal_shift {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsSimplex p) (hq : IsSimplex q) (d : X → ℝ) (c : ℝ) :
    ∑ i, (d i + c) * (p i - q i) = ∑ i, d i * (p i - q i) := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ((isSimplex_iff _).mp hp).2, ((isSimplex_iff _).mp hq).2, sub_self, mul_zero, add_zero]

/-- For `G(p) = ∑ pᵢ²`, the exact residual of the supporting plane with slope `2q` is a sum of
squares. The identity does not require the vectors to be normalized. -/
theorem quadratic_support_residual {X : Type*} [Fintype X] (p q : X → ℝ) :
    (∑ i, p i ^ 2) - ((∑ i, q i ^ 2) + ∑ i, 2 * q i * (p i - q i)) =
      ∑ i, (p i - q i) ^ 2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- If the true belief puts all mass on outcome one, a report that rules it out earns `-∞`;
if both put zero weight there, that coordinate contributes zero instead. -/
theorem log_at_vertices :
    ERealScoringRule.expectedScore (Fin 2) (ERealScoringRule.logRule (Fin 2))
      ![0, 1] ![1, 0] = ⊥ ∧
    ERealScoringRule.expectedScore (Fin 2) (ERealScoringRule.logRule (Fin 2))
      ![1, 0] ![1, 0] = 0 := by
  norm_num [ERealScoringRule.expectedScore, ERealScoringRule.logRule, Fin.sum_univ_two]

/-- For the library's half-scaled quadratic reward, truthful reporting earns half the squared norm
of the belief in expectation. Its doubled value is the entropy in the supporting-plane exercise. -/
theorem quadratic_self_score {X : Type*} [Fintype X] (p : X → ℝ) (hp : IsSimplex p) :
    expectedScore X (quadraticRule X) p p = (∑ i, p i ^ 2) / 2 := by
  simp only [expectedScore, quadraticRule, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ((isSimplex_iff _).mp hp).2, one_mul, ← pow_two]
  ring

/-- The one-indicator Brier loss of moving from the true `3/4` to `1/2` rises by `1/16`. -/
theorem brier_three_quarters :
    let μ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0
      (⟨3/4, by norm_num, by norm_num⟩ : unitInterval)
    (∫ y, (y - 1/2) ^ 2 ∂μ) - (∫ y, (y - 3/4) ^ 2 ∂μ) = 1/16 := by
  dsimp only
  rw [integral_bernoulli_squared_error, integral_bernoulli_squared_error]
  norm_num

/-- For any initial binary holdings a signed complete basket costs its face value, while both
prices stay fixed. `s` need not be infinitesimal or positive. -/
theorem binary_complete_basket {b : ℝ} (hb : 0 < b) (q : Fin 2 → ℝ) (s : ℝ) :
    lmsrCost b (fun i => q i + s) - lmsrCost b q = s ∧
    lmsrPrice b (fun i => q i + s) 0 = lmsrPrice b q 0 ∧
    lmsrPrice b (fun i => q i + s) 1 = lmsrPrice b q 1 := by
  refine ⟨?_, lmsrPrice_add_const b q s 0, lmsrPrice_add_const b q s 1⟩
  rw [lmsrCost_add_const hb.ne']; ring

open MathlibExt.GameTheory.PeerPrediction

/-- Two equiprobable states give the same fair binary signal law, so signals of distinct
respondents are independent even before conditioning on the state. -/
noncomputable def fairIndependent : SignalModel (Fin 2) (Fin 2) where
  prior := fun _ => 1/2
  prior_pos := fun _ => by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik := fun _ _ => 1/2
  lik_pos := fun _ _ => by norm_num
  lik_sum := fun _ => by norm_num [Fin.sum_univ_two]

/-- With fair independent signals, both possible announcements induce the same peer law. Even
against a truthful peer the announced signal cannot affect expected reward, under any score. -/
theorem irrelevant_peer_tie (R : ScoringRule (Fin 2)) :
    ¬ fairIndependent.StochasticallyRelevant ∧
      fairIndependent.interimPayoff R 1 0 id = fairIndependent.interimPayoff R 1 1 id := by
  have eq : fairIndependent.peerPosterior 0 = fairIndependent.peerPosterior 1 := by
    funext i
    norm_num [SignalModel.peerPosterior, SignalModel.pairLaw, SignalModel.signalProb,
      fairIndependent, Fin.sum_univ_two]
  exact ⟨fun h => (by decide : (0 : Fin 2) ≠ 1) (h eq),
    fairIndependent.interimPayoff_eq_of_peerPosterior_eq R eq 1 id⟩

/-- In the same independent model, truthful participation is a weak Bayesian Nash equilibrium for
Prelec's payment: no unilateral change of answer and forecast improves the interim score. -/
theorem irrelevant_truth_serum (α : ℝ) (hα : 0 < α) :
    MathlibExt.GameTheory.BayesianTruthSerum.TruthfulBayesNash fairIndependent α :=
  MathlibExt.GameTheory.BayesianTruthSerum.truthfulBayesNash fairIndependent hα

/-- At zero shares the binary price for outcome `1` is `1/2`. On an always-success sample of
positive length, that constant forecast has squared calibration error `1/4`. -/
theorem fair_price_not_calibrated (b : ℝ) {t : ℕ} [NeZero t] :
    lmsrPrice b (0 : Fin 2 → ℝ) 1 = 1/2 ∧
      realCalibrationScore (fun _ : Fin t => 1/2) (fun _ => true) = 1/4 := by
  constructor
  · norm_num [lmsrPrice, Real.softmax, Fin.sum_univ_two]
  · have h := (realCalibrationScore_threshold_lower_bound (fun _ : Fin t => (1:ℝ)/2)).2.mpr
      (fun _ => rfl)
    have hx : thresholdOutcome ∘ (fun _ : Fin t => (1:ℝ)/2) = fun _ => true := by
      funext i; simp [thresholdOutcome]
    rwa [hx] at h

end MathlibExtTest.GameTheory.InformationElicitation
