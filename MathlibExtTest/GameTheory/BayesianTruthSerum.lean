/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianTruthSerum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Bayesian Truth Serum tests

Worked examples for `MathlibExt.GameTheory.BayesianTruthSerum` that unfold the actual
definitions.

- The fair two-state binary model with likelihoods `3/4` and `1/4`: state posteriors, the peer
  posteriors `5/8` and `3/8`, reciprocity, the population statistics, and the strict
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

/-! ### The fair binary model -/

/-- Fair prior on two states; state `0` gives answer `0` with probability `3/4`, state `1` gives
answer `1` with probability `3/4`. -/
noncomputable def binaryModel : SignalModel (Fin 2) (Fin 2) where
  prior := fun _ => 1 / 2
  prior_pos := fun _ => by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  lik_pos := by
    intro ω k
    fin_cases ω <;> fin_cases k <;> norm_num
  lik_sum := by
    intro ω
    fin_cases ω <;> norm_num [Fin.sum_univ_two]

theorem binary_signalProb (a : Fin 2) : binaryModel.signalProb a = 1 / 2 := by
  fin_cases a <;> norm_num [SignalModel.signalProb, binaryModel, Fin.sum_univ_two]

theorem binary_statePosterior (a ω : Fin 2) :
    binaryModel.statePosterior a ω = ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]] a ω := by
  unfold SignalModel.statePosterior
  rw [binary_signalProb]
  fin_cases a <;> fin_cases ω <;> norm_num [binaryModel]

theorem binary_peerPosterior (a k : Fin 2) :
    binaryModel.peerPosterior a k = ![![5 / 8, 3 / 8], ![3 / 8, 5 / 8]] a k := by
  rw [SignalModel.peerPosterior_eq_sum]
  simp only [binary_statePosterior, Fin.sum_univ_two]
  fin_cases a <;> fin_cases k <;> norm_num [binaryModel]

/-- The fixture values: `P(peer = 1 | own = 1) = 5/8` and `P(peer = 1 | own = 0) = 3/8`. -/
theorem binary_peerPosterior_one :
    binaryModel.peerPosterior 1 1 = 5 / 8 ∧ binaryModel.peerPosterior 0 1 = 3 / 8 := by
  simp [binary_peerPosterior]

/-- The two-observation posterior after own answer `1` and peer answer `1` puts `9/10` on
state `1`: `(3/4 * 3/4) / (5/8)`. -/
example : binaryModel.statePosteriorGivenPeer 1 1 1 = 9 / 10 := by
  unfold SignalModel.statePosteriorGivenPeer
  rw [binary_statePosterior, binary_peerPosterior]
  norm_num [binaryModel]

theorem binary_injective : Function.Injective binaryModel.statePosterior := by
  intro a b h
  have h0 := congrFun h 0
  rw [binary_statePosterior, binary_statePosterior] at h0
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0

/-- The truthful population's average log forecast of answer `0` in state `0`: three quarters of
the population (type `0`) forecast `5/8`, one quarter (type `1`) forecast `3/8`. -/
theorem binary_truthfulLogGeo :
    truthfulLogGeo binaryModel 0 0 = 3 / 4 * Real.log (5 / 8) + 1 / 4 * Real.log (3 / 8) := by
  simp only [truthfulLogGeo, logGeoMean, Fin.sum_univ_two, binary_peerPosterior]
  norm_num [binaryModel]

/-- Truthful answer frequencies are the state's category distribution. -/
example (ω : Fin 2) : answerFreq (binaryModel.lik ω) id = binaryModel.lik ω :=
  answerFreq_id _

/-- If every respondent answers `0`, the frequency of answer `0` is one in every state. -/
example (ω : Fin 2) : answerFreq (binaryModel.lik ω) (fun _ => 0) 0 = 1 := by
  simp [answerFreq, binaryModel.lik_sum]

/-- The realized score of a truthful type-`0` respondent in state `0`, from Eq. (2). -/
example (α : ℝ) :
    score α (binaryModel.lik 0) (truthfulLogGeo binaryModel 0) 0 (binaryModel.peerPosterior 0)
      = ((Real.log (3 / 4) - (3 / 4 * Real.log (5 / 8) + 1 / 4 * Real.log (3 / 8)) +
          α * (3 / 4 * Real.log ((5 / 8) / (3 / 4)) + 1 / 4 * Real.log ((3 / 8) / (1 / 4))) : ℝ) :
          EReal) := by
  rw [score_of_pos α _ _ 0 _ (binaryModel.lik_pos 0) (binaryModel.peerPosterior_pos 0),
    informationScore, binary_truthfulLogGeo]
  simp only [Fin.sum_univ_two, binary_peerPosterior]
  norm_num [binaryModel]

/-! ### Theorem T1 on the fixture -/

theorem binary_strict {α : ℝ} (hα : 0 < α) : StrictTruthfulBayesNash binaryModel α :=
  strictTruthfulBayesNash binaryModel hα binary_injective

/-- The fixture is stochastically relevant, so the corollary applies as well. -/
example {α : ℝ} (hα : 0 < α) : StrictTruthfulBayesNash binaryModel α := by
  refine strictTruthfulBayesNash_of_stochasticallyRelevant binaryModel hα ?_
  intro a b h
  have h0 := congrFun h 0
  rw [binary_peerPosterior, binary_peerPosterior] at h0
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0

theorem half_isSimplex : IsSimplex (fun _ : Fin 2 => (1 / 2 : ℝ)) :=
  (isSimplex_iff _).mpr ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

theorem binary_peerPosterior_ne_half : binaryModel.peerPosterior 1 ≠ fun _ => 1 / 2 := by
  intro h
  have := congrFun h 0
  rw [binary_peerPosterior] at this
  norm_num at this

/-- Prediction-only deviation: type `1` answers truthfully but forecasts `(1/2, 1/2)`. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binaryModel α id binaryModel.peerPosterior 1 1 (fun _ => 1 / 2) <
      interimScore binaryModel α id binaryModel.peerPosterior 1 1 (binaryModel.peerPosterior 1) :=
  binary_strict hα 1 1 _ half_isSimplex (Or.inr fun h => binary_peerPosterior_ne_half h.symm)

/-- Information-only deviation: type `1` answers `0` but forecasts truthfully. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binaryModel α id binaryModel.peerPosterior 1 0 (binaryModel.peerPosterior 1) <
      interimScore binaryModel α id binaryModel.peerPosterior 1 1 (binaryModel.peerPosterior 1) :=
  binary_strict hα 1 0 _ (binaryModel.isSimplex_peerPosterior 1) (Or.inl (by decide))

/-- Paired deviation: type `1` swaps both labels and reports exactly as type `0` would. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binaryModel α id binaryModel.peerPosterior 1 0 (binaryModel.peerPosterior 0) <
      interimScore binaryModel α id binaryModel.peerPosterior 1 1 (binaryModel.peerPosterior 1) :=
  binary_strict hα 1 0 _ (binaryModel.isSimplex_peerPosterior 0) (Or.inl (by decide))

/-- The expected information advantage on the fixture is strictly positive. -/
example :
    0 < expectedInformationScore binaryModel 1 1 - expectedInformationScore binaryModel 1 0 :=
  informationGap_pos binaryModel 1 0 fun h => absurd (binary_injective h) (by decide)

/-! ### Boundary cases -/

theorem point_isSimplex : IsSimplex (![1, 0] : Fin 2 → ℝ) :=
  (isSimplex_iff _).mpr ⟨fun k => by fin_cases k <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- A forecast assigning zero to an answer of positive frequency scores `⊥` in every state. -/
example {α : ℝ} (hα : 0 < α) (ω b : Fin 2) :
    score α (binaryModel.lik ω) (truthfulLogGeo binaryModel ω) b ![1, 0] = ⊥ :=
  score_eq_bot hα _ _ b _
    ((isSimplex_iff _).mpr ⟨fun k => (binaryModel.lik_pos ω k).le, binaryModel.lik_sum ω⟩) 1
    (binaryModel.lik_pos ω 1) (by simp)

/-- The boundary forecast `(1, 0)` has interim score `⊥`, strictly below the finite truthful
score. -/
example {α : ℝ} (hα : 0 < α) :
    interimScore binaryModel α id binaryModel.peerPosterior 0 0 ![1, 0] = ⊥ ∧
      interimScore binaryModel α id binaryModel.peerPosterior 0 0 ![1, 0] <
        interimScore binaryModel α id binaryModel.peerPosterior 0 0
          (binaryModel.peerPosterior 0) :=
  ⟨interimScore_truthful_eq_bot binaryModel hα 0 0 _ 1 (by simp),
    binary_strict hα 0 0 _ point_isSimplex
      (Or.inr fun h => by
        have := congrFun h 1
        rw [binary_peerPosterior] at this
        norm_num at this)⟩

/-- With `α = 0`, a strictly positive prediction-only deviation ties: positivity of `α` is needed
for the forecast to matter. -/
example :
    interimScore binaryModel 0 id binaryModel.peerPosterior 1 1 (fun _ => 1 / 2) =
      interimScore binaryModel 0 id binaryModel.peerPosterior 1 1
        (binaryModel.peerPosterior 1) := by
  rw [interimScore_truthful_of_pos binaryModel 0 1 1 _ (fun _ => by norm_num),
    interimScore_truthful_self]
  simp

/-- An irrelevant signal: both states give each answer with probability `1/2`. -/
noncomputable def irrelevantModel : SignalModel (Fin 2) (Fin 2) where
  prior := fun _ => 1 / 2
  prior_pos := fun _ => by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik := fun _ _ => 1 / 2
  lik_pos := fun _ _ => by norm_num
  lik_sum := fun _ => by norm_num [Fin.sum_univ_two]

theorem irrelevant_statePosterior_eq :
    irrelevantModel.statePosterior 0 = irrelevantModel.statePosterior 1 := by
  funext ω
  simp [SignalModel.statePosterior, SignalModel.signalProb, irrelevantModel]

/-- Without distinct posteriors the strict theorem's hypothesis fails. -/
example : ¬ Function.Injective irrelevantModel.statePosterior :=
  fun h => absurd (h irrelevant_statePosterior_eq) (by decide)

/-- When posteriors collapse, an information-only deviation ties exactly. -/
example (α : ℝ) :
    interimScore irrelevantModel α id irrelevantModel.peerPosterior 0 1
        (irrelevantModel.peerPosterior 0) =
      interimScore irrelevantModel α id irrelevantModel.peerPosterior 0 0
        (irrelevantModel.peerPosterior 0) := by
  rw [interimScore_truthful_of_pos irrelevantModel α 0 1 _ (irrelevantModel.peerPosterior_pos 0),
    interimScore_truthful_self]
  have hpred : irrelevantModel.peerPosterior 0 = irrelevantModel.peerPosterior 1 := by
    funext k
    rw [SignalModel.peerPosterior_eq_sum, SignalModel.peerPosterior_eq_sum,
      irrelevant_statePosterior_eq]
  have hgap := informationGap_eq irrelevantModel 0 1
  rw [← irrelevant_statePosterior_eq, ← hpred] at hgap
  simp only [div_self (irrelevantModel.statePosterior_pos 0 _).ne',
    div_self (irrelevantModel.peerPosterior_pos 0 _).ne', Real.log_one, mul_zero,
    Finset.sum_const_zero, sub_zero] at hgap
  have hE : expectedInformationScore irrelevantModel 0 1 =
      expectedInformationScore irrelevantModel 0 0 := by linarith
  rw [hE]

/-! ### The mechanism's specific choices -/

/-- The information score uses the geometric mean of forecasts: in state `0` the truthful
average log forecast of answer `0` is strictly below the log of the arithmetic mean forecast
`3/4 * 5/8 + 1/4 * 3/8 = 9/16`, so replacing one by the other changes the mechanism. -/
example : truthfulLogGeo binaryModel 0 0 < Real.log (3 / 4 * (5 / 8) + 1 / 4 * (3 / 8)) := by
  rw [binary_truthfulLogGeo]
  have h := strictConcaveOn_log_Ioi.2 (show (5 / 8 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3 / 8 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num) (show (0 : ℝ) < 3 / 4 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num)
  simpa [smul_eq_mul] using h

/-- The prediction term is `∑ k, x̄_k * log (y_k / x̄_k)`, not the label-swapped
`∑ k, y_k * log (x̄_k / y_k)`: at the forecast `(1, 0)` the former is `⊥` while the latter is
the finite number `log (3/4)`. -/
example :
    predictionScore (binaryModel.lik 0) ![1, 0] = ⊥ ∧
      ∑ k, (![1, 0] : Fin 2 → ℝ) k * Real.log (binaryModel.lik 0 k / ![1, 0] k) =
        Real.log (3 / 4) := by
  refine ⟨predictionScore_eq_bot _ _
    ((isSimplex_iff _).mpr ⟨fun k => (binaryModel.lik_pos 0 k).le, binaryModel.lik_sum 0⟩) 1
      (binaryModel.lik_pos 0 1) (by simp), ?_⟩
  simp [Fin.sum_univ_two, binaryModel]

end MathlibExtTest.GameTheory.BayesianTruthSerum
