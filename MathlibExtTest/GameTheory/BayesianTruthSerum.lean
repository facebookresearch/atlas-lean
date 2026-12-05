/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianTruthSerum
public import MathlibExtTest.GameTheory.PeerPrediction.CommonPrior
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Bayesian Truth Serum tests

Worked examples for `MathlibExt.GameTheory.BayesianTruthSerum` that unfold the actual
definitions.

- The shared fair two-state binary model with likelihoods `3/4` and `1/4`: state posteriors,
  the peer posteriors `5/8` and `3/8`, reciprocity, the population statistics, and the strict
  equilibrium theorem applied to a prediction-only, an information-only and a label-swapped
  (paired) deviation.
- Boundary cases: a forecast with a zero entry scores `⊥`; with `α = 0` a prediction-only
  deviation ties; with an irrelevant signal (both states give `1/2`) the posteriors coincide and
  an information-only deviation ties, so distinct posteriors are needed for strictness.
- The geometric mean of forecasts in the information score is not the arithmetic mean, and the
  prediction term is not its label-swapped reverse.
-/

namespace MathlibExtTest.GameTheory.BayesianTruthSerum

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.PeerPrediction
open MathlibExt.GameTheory.BayesianTruthSerum
open MathlibExtTest.GameTheory.PeerPrediction.CommonPrior
  (binary irrelevant binary_signalProb binary_peerPosterior binary_stochasticallyRelevant)

/-! ### The fair binary model -/

/-! The models `binary` and `irrelevant` are the shared test models of
`MathlibExtTest.GameTheory.PeerPrediction.CommonPrior`: a fair prior, and `lik ω s` equal to
`3/4` when `s = ω` and `1/4` otherwise (respectively `1/2` everywhere). -/

/-- The state posterior of the binary model: `3/4` on the state equal to one's own answer. -/
theorem binary_statePosterior (a ω : Fin 2) :
    binary.statePosterior a ω = if a = ω then 3 / 4 else 1 / 4 := by
  rw [SignalModel.statePosterior, binary_signalProb]
  fin_cases a <;> fin_cases ω <;> norm_num [binary]

/-- The two-observation posterior after own answer `1` and peer answer `1` puts `9/10` on
state `1`: `(3/4 * 3/4) / (5/8)`. -/
example : binary.statePosteriorGivenPeer 1 1 1 = 9 / 10 := by
  unfold SignalModel.statePosteriorGivenPeer
  rw [binary_statePosterior, binary_peerPosterior]
  norm_num [binary]

/-- Distinct answers of the binary model have distinct state posteriors. -/
theorem binary_injective : Function.Injective binary.statePosterior := by
  intro a b h
  have h0 := congrFun h 0
  rw [binary_statePosterior, binary_statePosterior] at h0
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0

/-- The truthful population's average log forecast of answer `0` in state `0`: three quarters of
the population (type `0`) forecast `5/8`, one quarter (type `1`) forecast `3/8`. -/
theorem binary_truthfulLogGeo :
    truthfulLogGeo binary 0 0 = 3 / 4 * Real.log (5 / 8) + 1 / 4 * Real.log (3 / 8) := by
  simp only [truthfulLogGeo, logGeoMean, Fin.sum_univ_two, binary_peerPosterior]
  norm_num [binary]

/-- Truthful answer frequencies are the state's category distribution. -/
example (ω : Fin 2) : answerFreq (binary.lik ω) id = binary.lik ω :=
  answerFreq_id _

/-- If every respondent answers `0`, the frequency of answer `0` is one in every state. -/
example (ω : Fin 2) : answerFreq (binary.lik ω) (fun _ => 0) 0 = 1 := by
  simp [answerFreq, binary.lik_sum]

/-- The realized score of a truthful type-`0` respondent in state `0`, from Eq. (2). -/
example (α : ℝ) :
    score α (binary.lik 0) (truthfulLogGeo binary 0) 0 (binary.peerPosterior 0)
      = ((Real.log (3 / 4) - (3 / 4 * Real.log (5 / 8) + 1 / 4 * Real.log (3 / 8)) +
          α * (3 / 4 * Real.log ((5 / 8) / (3 / 4)) + 1 / 4 * Real.log ((3 / 8) / (1 / 4))) : ℝ) :
          EReal) := by
  rw [score_of_pos α _ _ 0 _ (binary.lik_pos 0) (binary.peerPosterior_pos 0),
    informationScore, binary_truthfulLogGeo]
  simp only [Fin.sum_univ_two, binary_peerPosterior]
  norm_num [binary]

/-! ### Theorem T1 on the fixture -/

theorem binary_strict {α : ℝ} (hα : 0 < α) : StrictTruthfulBayesNash binary α :=
  strictTruthfulBayesNash binary hα binary_injective

/-- The fixture is stochastically relevant, so the corollary applies as well. -/
example {α : ℝ} (hα : 0 < α) : StrictTruthfulBayesNash binary α :=
  strictTruthfulBayesNash_of_stochasticallyRelevant binary hα binary_stochasticallyRelevant

theorem half_isSimplex : IsSimplex (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
  (isSimplex_iff _).mpr ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

theorem binary_peerPosterior_ne_half : binary.peerPosterior 1 ≠ fun _ => 1 / 2 := by
  intro h
  have := congrFun h 0
  rw [binary_peerPosterior] at this
  norm_num at this

/-- Prediction-only deviation: type `1` answers truthfully but forecasts `(1/2, 1/2)`. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binary α id binary.peerPosterior 1 1 (fun _ => 1 / 2) <
      interimScore binary α id binary.peerPosterior 1 1 (binary.peerPosterior 1) :=
  binary_strict hα 1 1 _ half_isSimplex (Or.inr fun h => binary_peerPosterior_ne_half h.symm)

/-- Information-only deviation: type `1` answers `0` but forecasts truthfully. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binary α id binary.peerPosterior 1 0 (binary.peerPosterior 1) <
      interimScore binary α id binary.peerPosterior 1 1 (binary.peerPosterior 1) :=
  binary_strict hα 1 0 _ (binary.isSimplex_peerPosterior 1) (Or.inl (by decide))

/-- Paired deviation: type `1` swaps both labels and reports exactly as type `0` would. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binary α id binary.peerPosterior 1 0 (binary.peerPosterior 0) <
      interimScore binary α id binary.peerPosterior 1 1 (binary.peerPosterior 1) :=
  binary_strict hα 1 0 _ (binary.isSimplex_peerPosterior 0) (Or.inl (by decide))

/-- The expected information advantage on the fixture is strictly positive. -/
example :
    0 < expectedInformationScore binary 1 1 - expectedInformationScore binary 1 0 :=
  informationGap_pos binary 1 0 fun h => absurd (binary_injective h) (by decide)

/-! ### Boundary cases -/

theorem point_isSimplex : IsSimplex (![1, 0] : Fin 2 → ℝ) :=
  (isSimplex_iff _).mpr ⟨fun k => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- A forecast assigning zero to an answer of positive frequency scores `⊥` in every state. -/
example {α : ℝ} (hα : 0 < α) (ω b : Fin 2) :
    score α (binary.lik ω) (truthfulLogGeo binary ω) b ![1, 0] = ⊥ :=
  score_eq_bot hα _ _ b _
    ((isSimplex_iff _).mpr ⟨fun k => (binary.lik_pos ω k).le, binary.lik_sum ω⟩) 1
    (binary.lik_pos ω 1) (by simp)

/-- The boundary forecast `(1, 0)` has interim score `⊥`, strictly below the finite truthful
score. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binary α id binary.peerPosterior 0 0 ![1, 0] = ⊥ ∧
      interimScore binary α id binary.peerPosterior 0 0 ![1, 0] <
        interimScore binary α id binary.peerPosterior 0 0
          (binary.peerPosterior 0) :=
  ⟨interimScore_truthful_eq_bot binary hα 0 0 _ 1 (by simp),
    binary_strict hα 0 0 _ point_isSimplex
      (Or.inr fun h => by
        have := congrFun h 1
        rw [binary_peerPosterior] at this
        norm_num at this)⟩

/-- With `α = 0`, a strictly positive prediction-only deviation ties: positivity of `α` is needed
for the forecast to matter. -/
example :
    interimScore binary 0 id binary.peerPosterior 1 1 (fun _ => 1 / 2) =
      interimScore binary 0 id binary.peerPosterior 1 1
        (binary.peerPosterior 1) := by
  rw [interimScore_truthful_of_pos binary 0 1 1 _ (fun _ => by norm_num),
    interimScore_truthful_self]
  simp

/-- In the shared irrelevant model (likelihood `1/2` everywhere) the two state posteriors
coincide. -/
theorem irrelevant_statePosterior_eq :
    irrelevant.statePosterior 0 = irrelevant.statePosterior 1 := by
  funext ω
  simp [SignalModel.statePosterior, SignalModel.signalProb, irrelevant]

/-- Without distinct posteriors the strict theorem's hypothesis fails. -/
example : ¬ Function.Injective irrelevant.statePosterior :=
  fun h => absurd (h irrelevant_statePosterior_eq) (by decide)

/-- When posteriors collapse, an information-only deviation ties exactly. -/
example (α : ℝ) :
    interimScore irrelevant α id irrelevant.peerPosterior 0 1
        (irrelevant.peerPosterior 0) =
      interimScore irrelevant α id irrelevant.peerPosterior 0 0
        (irrelevant.peerPosterior 0) := by
  rw [interimScore_truthful_of_pos irrelevant α 0 1 _ (irrelevant.peerPosterior_pos 0),
    interimScore_truthful_self]
  have hpred : irrelevant.peerPosterior 0 = irrelevant.peerPosterior 1 := by
    funext k
    rw [SignalModel.peerPosterior_eq_sum, SignalModel.peerPosterior_eq_sum,
      irrelevant_statePosterior_eq]
  have hgap := informationGap_eq irrelevant 0 1
  rw [← irrelevant_statePosterior_eq, ← hpred] at hgap
  simp only [div_self (irrelevant.statePosterior_pos 0 _).ne',
    div_self (irrelevant.peerPosterior_pos 0 _).ne', Real.log_one, mul_zero,
    Finset.sum_const_zero, sub_zero] at hgap
  have hE : expectedInformationScore irrelevant 0 1 =
      expectedInformationScore irrelevant 0 0 := by linarith
  rw [hE]

/-! ### The mechanism's specific choices -/

/-- The information score uses the geometric mean of forecasts: in state `0` the truthful
average log forecast of answer `0` is strictly below the log of the arithmetic mean forecast
`3/4 * 5/8 + 1/4 * 3/8 = 9/16`, so replacing one by the other changes the mechanism. -/
example : truthfulLogGeo binary 0 0 < Real.log (3 / 4 * (5 / 8) + 1 / 4 * (3 / 8)) := by
  rw [binary_truthfulLogGeo]
  have h := strictConcaveOn_log_Ioi.2 (show (5 / 8 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 / 8 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num) (show (0 : ℝ) < 3 / 4 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  simpa [smul_eq_mul] using h

/-- The prediction term is `∑ k, x̄_k * log (y_k / x̄_k)`, not the label-swapped
`∑ k, y_k * log (x̄_k / y_k)`: at the forecast `(1, 0)` the former is `⊥` while the latter is
the finite number `log (3/4)`. -/
example :
    predictionScore (binary.lik 0) ![1, 0] = ⊥ ∧
      ∑ k, (![1, 0] : Fin 2 → ℝ) k * Real.log (binary.lik 0 k / ![1, 0] k) =
        Real.log (3 / 4) := by
  refine ⟨predictionScore_eq_bot _ _
    ((isSimplex_iff _).mpr ⟨fun k => (binary.lik_pos 0 k).le, binary.lik_sum 0⟩) 1
      (binary.lik_pos 0 1) (by simp), ?_⟩
  simp [Fin.sum_univ_two, binary]

end MathlibExtTest.GameTheory.BayesianTruthSerum
