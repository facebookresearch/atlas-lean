/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.PeerPrediction.CommonPrior
public import MathlibExt.GameTheory.ProperScoringEReal
import Mathlib.Algebra.BigOperators.Field

/-!
# Bayesian Truth Serum: the limiting-frequency game

Drazen Prelec, *A Bayesian Truth Serum for Subjective Data*, Science 306 (2004), 462–466,
<https://doi.org/10.1126/science.1102081>: the scoring formula Eq. (2) and Theorem T1
(p. 463, collective truth-telling is a Bayesian Nash equilibrium of the limiting game).

## Model

The common-prior signal model `MathlibExt.GameTheory.PeerPrediction.SignalModel`: finite
latent states with a strictly positive prior, and in each state `ω` a strictly interior
distribution `lik ω` on a finite set of answers. A respondent's type (true answer) is an
independent draw from `lik ω`, conditionally on the state.

In the source the respondents form a countably infinite sequence and the score uses limits of
sample frequencies: the limiting frequency of each answer and the limit of the sample average of
the log forecasts. This module formalizes the finite-state, full-support specialization of that
limiting-frequency game. In state `ω` the limiting frequency of type `t` is taken to be
`lik ω t`, and the statistics in the score are computed from the other respondents' reports
only. Changing one respondent's report does not change a limit of sample frequencies, so a
unilateral deviation changes the respondent's own score arguments and nothing else. No law of
large numbers and no finite-population result is proved.

A respondent of type `a` holds the state posterior `statePosterior a` and predicts the
population answer frequencies by their posterior mean, which is the peer posterior
`peerPosterior a` (`SignalModel.peerPosterior_eq_sum`). The weak equilibrium statement needs no
assumption on the posteriors; the strict statement assumes, as the source does, that distinct
types have distinct state posteriors.

## Score

With answer frequencies `x̄`, population average log forecasts `log ȳ_k` (the log of the
geometric mean of the forecasts), and `α > 0`, a respondent answering `b` with forecast `y` scores
`log (x̄_b / ȳ_b) + α * ∑ k, x̄_k * log (y_k / x̄_k)`.
The source's forecasts are strictly positive probability vectors. This module extends the score
to every forecast in the simplex: the prediction term is computed with the extended-real
logarithmic rule, so for `α > 0` a forecast in the simplex assigning probability zero to an answer
of positive frequency scores `⊥`. The helpers below are total functions of arbitrary vectors. They
compute the source's score only when the answer frequencies are strictly positive, every type
with positive weight forecasts a strictly positive probability vector (as in the truthful
population), and the respondent's own forecast is a strictly positive probability vector; the
boundary extension above is the only other case given a meaning. Elsewhere, for example at a
zero frequency or an unnormalized forecast, the values are not BTS scores.

## Main results

- `SignalModel.statePosteriorGivenPeer`: the state posterior given one's own type and one peer's
  type (two observations).
- `SignalModel.stateKL_sub_peerKL_eq`: the state divergence minus the peer divergence between two
  types is the average divergence between their two-observation posteriors (a chain rule), hence
  `peerKL_le_stateKL` (data processing through the common likelihood channel) and
  `peerKL_lt_stateKL` under distinct posteriors.
- `informationGap_eq`: the expected information-score advantage of the true type `a` over a
  false answer `b` is `D(state | a ‖ state | b) − D(peer | a ‖ peer | b)`.
- `predictionGap_eq`: for a strictly positive `y`, the expected prediction-score advantage of
  the true forecast is `∑ k, P(k | a) * log (P(k | a) / y k)`, which is the divergence
  `D(peer | a ‖ y)` when `y` is a probability vector.
- `truthfulBayesNash`: Theorem T1, every unilateral deviation `(b, y)` with `y` in the simplex is
  weakly unprofitable for every `α > 0`.
- `strictTruthfulBayesNash`: under distinct state posteriors every deviation is strictly
  unprofitable; `strictTruthfulBayesNash_of_stochasticallyRelevant` derives the hypothesis from
  stochastic relevance.
- `predictionScore_eq_bot`, `interimScore_truthful_eq_bot`: a forecast giving probability zero
  to some answer scores `⊥`.

No uniqueness of the equilibrium and no finite-population statement is claimed.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-! ### Two-observation posteriors and divergence identities -/

namespace MathlibExt.GameTheory.PeerPrediction.SignalModel

variable {Ω K : Type*} [Fintype Ω] [Fintype K] (M : SignalModel Ω K)

/-- Bayes' rule: `P(ω | a) * P(a) = prior ω * lik ω a`. -/
theorem statePosterior_mul_signalProb (a : K) (ω : Ω) :
    M.statePosterior a ω * M.signalProb a = M.prior ω * M.lik ω a :=
  div_mul_cancel₀ _ (M.signalProb_pos a).ne'

/-- Logarithmic form of Bayes' rule: for types `a`, `b` and a state `ω`,
`log (lik ω a) − log (lik ω b) =
(log P(ω | a) − log P(ω | b)) + (log P(a) − log P(b))`, where `P(ω | ·)` is `statePosterior`
and `P(·)` is `signalProb`. -/
theorem log_lik_sub (a b : K) (ω : Ω) :
    Real.log (M.lik ω a) - Real.log (M.lik ω b) =
      (Real.log (M.statePosterior a ω) - Real.log (M.statePosterior b ω)) +
        (Real.log (M.signalProb a) - Real.log (M.signalProb b)) := by
  have h1 := congrArg Real.log (M.statePosterior_mul_signalProb a ω)
  have h2 := congrArg Real.log (M.statePosterior_mul_signalProb b ω)
  rw [Real.log_mul (M.statePosterior_pos a ω).ne' (M.signalProb_pos a).ne',
    Real.log_mul (M.prior_pos ω).ne' (M.lik_pos ω a).ne'] at h1
  rw [Real.log_mul (M.statePosterior_pos b ω).ne' (M.signalProb_pos b).ne',
    Real.log_mul (M.prior_pos ω).ne' (M.lik_pos ω b).ne'] at h2
  linarith

/-- Logarithmic form of Bayes reciprocity: for types `a`, `b` and `t`,
`log P(peer = a | t) − log P(peer = b | t) =
(log P(peer = t | a) − log P(peer = t | b)) + (log P(a) − log P(b))`, where `P(peer = · | ·)`
is `peerPosterior` and `P(·)` is `signalProb`. -/
theorem log_peerPosterior_sub (a b t : K) :
    Real.log (M.peerPosterior t a) - Real.log (M.peerPosterior t b) =
      (Real.log (M.peerPosterior a t) - Real.log (M.peerPosterior b t)) +
        (Real.log (M.signalProb a) - Real.log (M.signalProb b)) := by
  have h1 := congrArg Real.log (M.signalProb_mul_peerPosterior_comm t a)
  have h2 := congrArg Real.log (M.signalProb_mul_peerPosterior_comm t b)
  rw [Real.log_mul (M.signalProb_pos t).ne' (M.peerPosterior_pos t a).ne',
    Real.log_mul (M.signalProb_pos a).ne' (M.peerPosterior_pos a t).ne'] at h1
  rw [Real.log_mul (M.signalProb_pos t).ne' (M.peerPosterior_pos t b).ne',
    Real.log_mul (M.signalProb_pos b).ne' (M.peerPosterior_pos b t).ne'] at h2
  linarith

/-- The two-observation state posterior `P(ω | own = a, peer = t)`, given one's own type `a` and
one peer's type `t`: `statePosterior a ω * lik ω t / peerPosterior a t`. -/
noncomputable def statePosteriorGivenPeer (a t : K) (ω : Ω) : ℝ :=
  M.statePosterior a ω * M.lik ω t / M.peerPosterior a t

/-- The two-observation state posterior is strictly positive. -/
theorem statePosteriorGivenPeer_pos (a t : K) (ω : Ω) : 0 < M.statePosteriorGivenPeer a t ω :=
  div_pos (mul_pos (M.statePosterior_pos a ω) (M.lik_pos ω t)) (M.peerPosterior_pos a t)

/-- The two-observation state posterior sums to one over states. -/
theorem sum_statePosteriorGivenPeer (a t : K) : ∑ ω, M.statePosteriorGivenPeer a t ω = 1 := by
  unfold statePosteriorGivenPeer
  rw [← Finset.sum_div, ← M.peerPosterior_eq_sum]
  exact div_self (M.peerPosterior_pos a t).ne'

/-- The two-observation state posterior is a probability distribution on states. -/
theorem isSimplex_statePosteriorGivenPeer (a t : K) :
    IsSimplex (M.statePosteriorGivenPeer a t) :=
  (isSimplex_iff _).mpr ⟨fun ω => (M.statePosteriorGivenPeer_pos a t ω).le,
    M.sum_statePosteriorGivenPeer a t⟩

/-- `P(peer = t | a) * P(ω | a, peer = t) = P(ω | a) * lik ω t`. -/
theorem peerPosterior_mul_statePosteriorGivenPeer (a t : K) (ω : Ω) :
    M.peerPosterior a t * M.statePosteriorGivenPeer a t ω = M.statePosterior a ω * M.lik ω t := by
  unfold statePosteriorGivenPeer
  rw [mul_div_cancel₀ _ (M.peerPosterior_pos a t).ne']

/-- `log P(ω | a, peer = t) = log P(ω | a) + log (lik ω t) − log P(peer = t | a)`. -/
theorem log_statePosteriorGivenPeer (a t : K) (ω : Ω) :
    Real.log (M.statePosteriorGivenPeer a t ω) =
      Real.log (M.statePosterior a ω) + Real.log (M.lik ω t) -
        Real.log (M.peerPosterior a t) := by
  unfold statePosteriorGivenPeer
  rw [Real.log_div (mul_pos (M.statePosterior_pos a ω) (M.lik_pos ω t)).ne'
    (M.peerPosterior_pos a t).ne', Real.log_mul (M.statePosterior_pos a ω).ne'
    (M.lik_pos ω t).ne']

/-- If the two-observation posteriors of types `a` and `b` coincide for one peer type `t`, then
the state posteriors of `a` and `b` coincide. -/
theorem statePosterior_eq_of_statePosteriorGivenPeer_eq (a b t : K)
    (h : M.statePosteriorGivenPeer b t = M.statePosteriorGivenPeer a t) :
    M.statePosterior a = M.statePosterior b := by
  have hs : ∀ ω, M.statePosterior a ω * M.peerPosterior b t =
      M.statePosterior b ω * M.peerPosterior a t := by
    intro ω
    have h' := congrFun h ω
    unfold statePosteriorGivenPeer at h'
    rw [div_eq_div_iff (M.peerPosterior_pos b t).ne' (M.peerPosterior_pos a t).ne'] at h'
    apply mul_left_cancel₀ (M.lik_pos ω t).ne'
    linear_combination -h'
  have hpred : M.peerPosterior b t = M.peerPosterior a t := by
    have := Finset.sum_congr rfl fun ω (_ : ω ∈ Finset.univ) => hs ω
    rw [← Finset.sum_mul, ← Finset.sum_mul, M.sum_statePosterior, M.sum_statePosterior, one_mul,
      one_mul] at this
    exact this
  funext ω
  have := hs ω
  rw [hpred] at this
  exact mul_right_cancel₀ (M.peerPosterior_pos a t).ne' this

/-- If the model is stochastically relevant (`peerPosterior` is injective), then
`statePosterior` is injective. -/
theorem statePosterior_injective_of_stochasticallyRelevant (h : M.StochasticallyRelevant) :
    Function.Injective M.statePosterior := by
  intro a b hab
  apply h
  funext k
  rw [M.peerPosterior_eq_sum, M.peerPosterior_eq_sum, hab]

/-- Chain rule: for types `a` and `b`,
`∑ ω, P(ω | a) * log (P(ω | a) / P(ω | b)) − ∑ t, P(t | a) * log (P(t | a) / P(t | b)) =
∑ t, P(t | a) * ∑ ω, P(ω | a, t) * log (P(ω | a, t) / P(ω | b, t))`, where `P(ω | ·)` is
`statePosterior`, `P(t | ·)` is `peerPosterior` and `P(ω | ·, t)` is
`statePosteriorGivenPeer`. -/
theorem stateKL_sub_peerKL_eq (a b : K) :
    ∑ ω, M.statePosterior a ω * Real.log (M.statePosterior a ω / M.statePosterior b ω) -
        ∑ t, M.peerPosterior a t * Real.log (M.peerPosterior a t / M.peerPosterior b t) =
      ∑ t, M.peerPosterior a t * ∑ ω, M.statePosteriorGivenPeer a t ω *
        Real.log (M.statePosteriorGivenPeer a t ω / M.statePosteriorGivenPeer b t ω) := by
  have hlog : ∀ t ω, Real.log (M.statePosteriorGivenPeer a t ω / M.statePosteriorGivenPeer b t ω) =
      Real.log (M.statePosterior a ω / M.statePosterior b ω) -
        Real.log (M.peerPosterior a t / M.peerPosterior b t) := by
    intro t ω
    rw [Real.log_div (M.statePosteriorGivenPeer_pos a t ω).ne'
        (M.statePosteriorGivenPeer_pos b t ω).ne',
      M.log_statePosteriorGivenPeer, M.log_statePosteriorGivenPeer,
      Real.log_div (M.statePosterior_pos a ω).ne' (M.statePosterior_pos b ω).ne',
      Real.log_div (M.peerPosterior_pos a t).ne' (M.peerPosterior_pos b t).ne']
    ring
  have hrhs : ∀ t, M.peerPosterior a t * ∑ ω, M.statePosteriorGivenPeer a t ω *
      Real.log (M.statePosteriorGivenPeer a t ω / M.statePosteriorGivenPeer b t ω) =
      ∑ ω, M.statePosterior a ω * M.lik ω t *
          Real.log (M.statePosterior a ω / M.statePosterior b ω) -
        M.peerPosterior a t * Real.log (M.peerPosterior a t / M.peerPosterior b t) := by
    intro t
    rw [Finset.mul_sum]
    simp_rw [hlog t, ← mul_assoc, M.peerPosterior_mul_statePosteriorGivenPeer, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← M.peerPosterior_eq_sum]
  rw [Finset.sum_congr rfl fun t _ => hrhs t, Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, M.lik_sum, mul_one]

end MathlibExt.GameTheory.PeerPrediction.SignalModel

namespace MathlibExt.GameTheory.BayesianTruthSerum

open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.PeerPrediction

/-! ### Gibbs' inequality on strictly positive distributions -/

/-- Gibbs' inequality for strictly positive distributions on a finite type, in KL form:
`∑ i, p i * log (p i / q i)` is nonnegative and is positive when `q ≠ p`. -/
private theorem kl_nonneg_and_pos {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : IsSimplex p)
    (hq : IsSimplex q) (hppos : ∀ i, 0 < p i) (hqpos : ∀ i, 0 < q i) :
    0 ≤ ∑ i, p i * Real.log (p i / q i) ∧ (q ≠ p → 0 < ∑ i, p i * Real.log (p i / q i)) := by
  have hsplit : ∑ i, p i * Real.log (p i / q i) =
      ∑ i, p i * Real.log (p i) - ∑ i, p i * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hppos i).ne' (hqpos i).ne']
    ring
  have hstrict : q ≠ p → 0 < ∑ i, p i * Real.log (p i / q i) := fun hne => by
    rw [hsplit, sub_pos]
    exact logScore_lt_of_fullSupport ι p q hp hq hne hqpos
  refine ⟨?_, hstrict⟩
  by_cases hqp : q = p
  · subst hqp
    simp [div_self, (hqpos _).ne']
  · exact (hstrict hqp).le

/-! ### Data processing through the common likelihood channel -/

variable {Ω K : Type*} [Fintype Ω] [Fintype K] (M : SignalModel Ω K)

/-- Data processing through the common likelihood channel: for types `a` and `b`,
`∑ t, P(t | a) * log (P(t | a) / P(t | b)) ≤ ∑ ω, P(ω | a) * log (P(ω | a) / P(ω | b))`, where
`P(t | ·)` is `peerPosterior` and `P(ω | ·)` is `statePosterior`. -/
theorem peerKL_le_stateKL (a b : K) :
    ∑ t, M.peerPosterior a t * Real.log (M.peerPosterior a t / M.peerPosterior b t) ≤
      ∑ ω, M.statePosterior a ω * Real.log (M.statePosterior a ω / M.statePosterior b ω) := by
  rw [← sub_nonneg, M.stateKL_sub_peerKL_eq]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (M.peerPosterior_pos a t).le
    (kl_nonneg_and_pos _ _ (M.isSimplex_statePosteriorGivenPeer a t)
      (M.isSimplex_statePosteriorGivenPeer b t) (M.statePosteriorGivenPeer_pos a t)
      (M.statePosteriorGivenPeer_pos b t)).1

/-- Strict data processing: for types `a` and `b` with `statePosterior a ≠ statePosterior b`,
`∑ t, P(t | a) * log (P(t | a) / P(t | b)) < ∑ ω, P(ω | a) * log (P(ω | a) / P(ω | b))`. -/
theorem peerKL_lt_stateKL (a b : K) (h : M.statePosterior a ≠ M.statePosterior b) :
    ∑ t, M.peerPosterior a t * Real.log (M.peerPosterior a t / M.peerPosterior b t) <
      ∑ ω, M.statePosterior a ω * Real.log (M.statePosterior a ω / M.statePosterior b ω) := by
  have : Nonempty K := ⟨a⟩
  rw [← sub_pos, M.stateKL_sub_peerKL_eq]
  exact Finset.sum_pos (fun t _ => mul_pos (M.peerPosterior_pos a t)
    ((kl_nonneg_and_pos _ _ (M.isSimplex_statePosteriorGivenPeer a t)
      (M.isSimplex_statePosteriorGivenPeer b t) (M.statePosteriorGivenPeer_pos a t)
      (M.statePosteriorGivenPeer_pos b t)).2
        fun he => h (M.statePosterior_eq_of_statePosteriorGivenPeer_eq a b t he)))
    Finset.univ_nonempty

/-! ### The mechanism -/

/-- The information score `log (x̄_b / ȳ_b)` of answer `b` (Prelec 2004, Eq. (2)), written as
`Real.log (freq b) - logGeo b`, where `freq` gives the population answer frequencies and
`logGeo b` the population average of the logarithms of the forecasts of `b`. It is the source's
information score only when `freq b > 0` and `logGeo b` is an average of logs of positive
forecasts; for `freq b = 0` the value is not a BTS score. -/
noncomputable def informationScore {K : Type*} (freq logGeo : K → ℝ) (b : K) : ℝ :=
  Real.log (freq b) - logGeo b

/-- The prediction score `∑ k, x̄_k * log (y_k / x̄_k)` of the forecast `y` (Prelec 2004,
Eq. (2)), computed as the extended-real expected logarithmic score of `y` under the frequencies
`freq` minus the finite term `∑ k, freq k * log (freq k)`. The definition accepts arbitrary
vectors. When `freq` is a probability distribution it is `⊥` if `y k = 0` for some `k` with
`freq k > 0` (`predictionScore_eq_bot`). When every entry of `freq` and `y` is strictly positive it
equals the real sum `∑ k, freq k * log (y k / freq k)` (`predictionScore_of_pos`), which is the
source's prediction score when `freq` are the answer frequencies and `y` is a probability
vector. -/
noncomputable def predictionScore {K : Type*} [Fintype K] (freq y : K → ℝ) : EReal :=
  ERealScoringRule.expectedScore K (ERealScoringRule.logRule K) freq y -
    ((∑ k, freq k * Real.log (freq k) : ℝ) : EReal)

/-- The Bayesian Truth Serum score of a respondent who answers `b` and forecasts `y`, with
prediction weight `α`: `log (x̄_b / ȳ_b) + α * ∑ k, x̄_k * log (y_k / x̄_k)` (Prelec 2004,
Eq. (2)). This total helper accepts arbitrary vectors and any real `α`. It is the score of Eq. (2)
when `freq` and `logGeo` are the statistics of a population with strictly positive answer
frequencies in which every type with positive weight forecasts a strictly positive probability
vector, `y` is a strictly positive probability vector, and `α ≥ 0`. The equilibrium theorem below
uses `α > 0`. With `freq` a
probability distribution and `α > 0`, the module's boundary extension gives `⊥` for a forecast `y`
in the simplex with `y k = 0` at an answer with `freq k > 0` (`score_eq_bot`). For other inputs the
value is not claimed to be a BTS score. -/
noncomputable def score {K : Type*} [Fintype K] (α : ℝ) (freq logGeo : K → ℝ) (b : K)
    (y : K → ℝ) : EReal :=
  (informationScore freq logGeo b : EReal) + (α : EReal) * predictionScore freq y

/-- The population average log forecast of answer `k` (the log of the geometric mean forecast),
when a fraction `w t` of the population has type `t` and type `t` forecasts `Y t`:
`∑ t, w t * log (Y t k)`. It is the source's statistic when `w` gives the type frequencies and
every type `t` with `w t > 0` forecasts a strictly positive probability vector `Y t`. If
`Y t k = 0` for some `t` with `w t > 0`, the source's geometric mean of the forecasts of `k` is
`0`, while `Real.log 0 = 0` makes this sum a finite number that is not the source's statistic;
non-normalized forecasts likewise fall outside the source's domain. -/
noncomputable def logGeoMean {K : Type*} [Fintype K] (w : K → ℝ) (Y : K → K → ℝ) (k : K) : ℝ :=
  ∑ t, w t * Real.log (Y t k)

/-- The population frequency of answer `k` when a fraction `w t` of the population has type `t`
and type `t` answers `r t`. -/
noncomputable def answerFreq {K : Type*} [Fintype K] [DecidableEq K] (w : K → ℝ) (r : K → K)
    (k : K) : ℝ :=
  ∑ t, if r t = k then w t else 0

/-- When every type answers truthfully (`r = id`), the answer frequencies are the type
frequencies: `answerFreq w id = w`. -/
theorem answerFreq_id {K : Type*} [Fintype K] [DecidableEq K] (w : K → ℝ) :
    answerFreq w id = w := by
  funext k
  simp [answerFreq]

/-- If `freq k > 0` and `y k > 0` for every answer `k` (neither vector need be normalized), the
prediction score equals the real sum `∑ k, freq k * log (y k / freq k)`. This is an algebraic
identity; it is the source's prediction score only on the source's domain. -/
theorem predictionScore_of_pos {K : Type*} [Fintype K] (freq y : K → ℝ)
    (hf : ∀ k, 0 < freq k) (hy : ∀ k, 0 < y k) :
    predictionScore freq y = ((∑ k, freq k * Real.log (y k / freq k) : ℝ) : EReal) := by
  have hE : ERealScoringRule.expectedScore K (ERealScoringRule.logRule K) freq y =
      ((∑ k, freq k * Real.log (y k) : ℝ) : EReal) := by
    change ∑ k, (freq k : EReal) * ERealScoringRule.logRule K y k = _
    rw [EReal.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ERealScoringRule.logRule_of_pos K y k (hy k), ← EReal.coe_mul]
  rw [predictionScore, hE, ← EReal.coe_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_div (hy k).ne' (hf k).ne']
  ring

/-- If `freq` is a probability distribution, `freq k > 0` and `y k = 0` for some answer `k`,
then the prediction score of `y` is `⊥`. No condition on `y` is needed besides `y k = 0`. -/
theorem predictionScore_eq_bot {K : Type*} [Fintype K] (freq y : K → ℝ) (hf : IsSimplex freq)
    (k : K) (hfk : 0 < freq k) (hyk : y k = 0) :
    predictionScore freq y = ⊥ := by
  have hE : ERealScoringRule.expectedScore K (ERealScoringRule.logRule K) freq y = ⊥ :=
    (ERealScoringRule.expectedScore_eq_bot_iff K _ freq y hf).mpr
      ⟨k, hfk, ERealScoringRule.logRule_of_eq_zero K y k hyk⟩
  rw [predictionScore, hE, EReal.bot_sub]

/-- For every real `α`, if `freq k > 0` and `y k > 0` for every answer `k` (neither vector need be
normalized), the score equals the real expression
`informationScore freq logGeo b + α * ∑ k, freq k * log (y k / freq k)`, which has the algebraic
form of Eq. (2). This does not identify the inputs with the source's domain. -/
theorem score_of_pos {K : Type*} [Fintype K] (α : ℝ) (freq logGeo : K → ℝ) (b : K)
    (y : K → ℝ) (hf : ∀ k, 0 < freq k) (hy : ∀ k, 0 < y k) :
    score α freq logGeo b y =
      ((informationScore freq logGeo b + α * ∑ k, freq k * Real.log (y k / freq k) : ℝ) :
        EReal) := by
  rw [score, predictionScore_of_pos freq y hf hy, ← EReal.coe_mul, ← EReal.coe_add]

/-- If `α > 0`, `freq` is a probability distribution, `freq k > 0` and `y k = 0` for some
answer `k`, then the score is `⊥`, whatever the answer `b` and the statistic `logGeo`. No
condition on `y` is needed besides `y k = 0`. -/
theorem score_eq_bot {K : Type*} [Fintype K] {α : ℝ} (hα : 0 < α) (freq logGeo : K → ℝ)
    (b : K) (y : K → ℝ) (hf : IsSimplex freq) (k : K) (hfk : 0 < freq k) (hyk : y k = 0) :
    score α freq logGeo b y = ⊥ := by
  rw [score, predictionScore_eq_bot freq y hf k hfk hyk,
    EReal.mul_bot_of_pos (EReal.coe_pos.mpr hα), EReal.add_bot]

/-! ### Expected scores when the others report truthfully -/

/-- The population average log forecast of answer `k` in state `ω` when every other respondent
forecasts truthfully: `∑ t, lik ω t * log (peerPosterior t k)`, an average of logs of positive
forecasts. -/
noncomputable def truthfulLogGeo (ω : Ω) (k : K) : ℝ :=
  logGeoMean (M.lik ω) M.peerPosterior k

/-- The expected information score of a respondent of type `a` who answers `b`, when the others
report truthfully: `∑ ω, P(ω | a) * log (x̄_b(ω) / ȳ_b(ω))`. -/
noncomputable def expectedInformationScore (a b : K) : ℝ :=
  ∑ ω, M.statePosterior a ω * informationScore (M.lik ω) (truthfulLogGeo M ω) b

/-- The expected real prediction score of a respondent of type `a` with forecast `y`, when the
others report truthfully: `∑ ω, P(ω | a) * ∑ k, x̄_k(ω) * log (y k / x̄_k(ω))`. For every `y` with
strictly positive entries, normalized or not, it is the expectation of the real prediction term
of `score`; it is the source's expected prediction score when `y` is also a probability vector. -/
noncomputable def expectedPredictionScore (a : K) (y : K → ℝ) : ℝ :=
  ∑ ω, M.statePosterior a ω * ∑ k, M.lik ω k * Real.log (y k / M.lik ω k)

/-- For a respondent of type `a`, the expected information score of answering `a` minus that of
answering `b` is
`∑ ω, P(ω | a) * (log P(ω | a) − log P(ω | b)) − ∑ t, P(t | a) * (log P(t | a) − log P(t | b))`,
where `P(ω | ·)` is `statePosterior` and `P(t | ·)` is `peerPosterior`. -/
theorem informationGap_eq_sub (a b : K) :
    expectedInformationScore M a a - expectedInformationScore M a b =
      ∑ ω, M.statePosterior a ω *
          (Real.log (M.statePosterior a ω) - Real.log (M.statePosterior b ω)) -
        ∑ t, M.peerPosterior a t *
          (Real.log (M.peerPosterior a t) - Real.log (M.peerPosterior b t)) := by
  have hgeo : ∀ ω, truthfulLogGeo M ω a - truthfulLogGeo M ω b =
      ∑ t, M.lik ω t * (Real.log (M.peerPosterior a t) - Real.log (M.peerPosterior b t)) +
        (Real.log (M.signalProb a) - Real.log (M.signalProb b)) := by
    intro ω
    unfold truthfulLogGeo logGeoMean
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, M.log_peerPosterior_sub a b, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, M.lik_sum, one_mul]
  have hpt : ∀ ω, M.statePosterior a ω * informationScore (M.lik ω) (truthfulLogGeo M ω) a -
      M.statePosterior a ω * informationScore (M.lik ω) (truthfulLogGeo M ω) b =
      M.statePosterior a ω * (Real.log (M.statePosterior a ω) - Real.log (M.statePosterior b ω)) -
        ∑ t, M.statePosterior a ω * M.lik ω t *
          (Real.log (M.peerPosterior a t) - Real.log (M.peerPosterior b t)) := by
    intro ω
    have h1 := M.log_lik_sub a b ω
    have h2 := hgeo ω
    simp_rw [mul_assoc, ← Finset.mul_sum]
    unfold informationScore
    rw [← mul_sub, ← mul_sub]
    congr 1
    linarith
  unfold expectedInformationScore
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun ω t => M.statePosterior a ω * M.lik ω t * _)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, ← M.peerPosterior_eq_sum]

/-- Expected information advantage of the true type `a` over a false answer `b`:
`D(P(state | a) ‖ P(state | b)) − D(P(peer | a) ‖ P(peer | b))`. -/
theorem informationGap_eq (a b : K) :
    expectedInformationScore M a a - expectedInformationScore M a b =
      ∑ ω, M.statePosterior a ω * Real.log (M.statePosterior a ω / M.statePosterior b ω) -
        ∑ t, M.peerPosterior a t * Real.log (M.peerPosterior a t / M.peerPosterior b t) := by
  rw [informationGap_eq_sub]
  congr 1
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Real.log_div (M.statePosterior_pos a ω).ne' (M.statePosterior_pos b ω).ne']
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Real.log_div (M.peerPosterior_pos a t).ne' (M.peerPosterior_pos b t).ne']

/-- For a respondent of type `a` and every answer `b`,
`expectedInformationScore M a b ≤ expectedInformationScore M a a`. -/
theorem informationGap_nonneg (a b : K) :
    0 ≤ expectedInformationScore M a a - expectedInformationScore M a b := by
  rw [informationGap_eq, sub_nonneg]
  exact peerKL_le_stateKL M a b

/-- For a respondent of type `a` and an answer `b` with `statePosterior a ≠ statePosterior b`,
`expectedInformationScore M a b < expectedInformationScore M a a`. -/
theorem informationGap_pos (a b : K) (h : M.statePosterior a ≠ M.statePosterior b) :
    0 < expectedInformationScore M a a - expectedInformationScore M a b := by
  rw [informationGap_eq, sub_pos]
  exact peerKL_lt_stateKL M a b h

/-- If `y k > 0` for every answer `k`, the expected prediction score of type `a` is
`∑ k, P(k | a) * log (y k) − ∑ ω, P(ω | a) * ∑ k, lik ω k * log (lik ω k)`, where
`P(k | a)` is `peerPosterior` and `P(ω | a)` is `statePosterior`; the second sum does not
depend on `y`. -/
theorem expectedPredictionScore_eq (a : K) (y : K → ℝ) (hy : ∀ k, 0 < y k) :
    expectedPredictionScore M a y =
      ∑ k, M.peerPosterior a k * Real.log (y k) -
        ∑ ω, M.statePosterior a ω * ∑ k, M.lik ω k * Real.log (M.lik ω k) := by
  have hpt : ∀ ω, M.statePosterior a ω * ∑ k, M.lik ω k * Real.log (y k / M.lik ω k) =
      ∑ k, M.statePosterior a ω * M.lik ω k * Real.log (y k) -
        M.statePosterior a ω * ∑ k, M.lik ω k * Real.log (M.lik ω k) := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_div (hy k).ne' (M.lik_pos ω k).ne']
    ring
  unfold expectedPredictionScore
  rw [Finset.sum_congr rfl fun ω _ => hpt ω, Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← M.peerPosterior_eq_sum]

/-- If `y k > 0` for every answer `k`, the expected prediction score of the peer posterior minus
that of `y` is `∑ k, P(k | a) * log (P(k | a) / y k)`. When `y` is also a probability vector this
is the divergence `D(P(peer | a) ‖ y)`; for an unnormalized `y` it need not be one, for example
`y = 2 • peerPosterior a` gives `−log 2`. -/
theorem predictionGap_eq (a : K) (y : K → ℝ) (hy : ∀ k, 0 < y k) :
    expectedPredictionScore M a (M.peerPosterior a) - expectedPredictionScore M a y =
      ∑ k, M.peerPosterior a k * Real.log (M.peerPosterior a k / y k) := by
  rw [expectedPredictionScore_eq M a _ (M.peerPosterior_pos a),
    expectedPredictionScore_eq M a y hy, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_div (M.peerPosterior_pos a k).ne' (hy k).ne']
  ring

/-! ### The limiting game and Theorem T1 -/

variable [DecidableEq K]

/-- The interim expected score of a respondent of type `a` who answers `b` and forecasts `y`,
when every other respondent of type `t` answers `r t` and forecasts `Y t`. In state `ω`, the
limiting frequency of type `t` is `lik ω t`; the limiting answer frequencies and average log
forecasts are computed from the others' strategy only, so the respondent's own report does not
affect them. The definition is total. It is the interim score of Eq. (2) when, in every state,
the others' answer frequencies are strictly positive and every type `t` forecasts a strictly
positive probability vector `Y t` (as for the truthful profile `(id, peerPosterior)` used below),
and `y` is a strictly positive probability vector, with `α ≥ 0`. Against the truthful profile with
`α > 0`, a forecast `y` in the simplex with a zero entry gets the boundary extension `⊥`
(`interimScore_truthful_eq_bot`). For other profiles and forecasts the value is not claimed to be
a BTS score. -/
noncomputable def interimScore (α : ℝ) (r : K → K) (Y : K → K → ℝ) (a b : K) (y : K → ℝ) :
    EReal :=
  ∑ ω, (M.statePosterior a ω : EReal) *
    score α (answerFreq (M.lik ω) r) (logGeoMean (M.lik ω) Y) b y

/-- Collective truth-telling is a Bayesian Nash equilibrium of the limiting game: when the other
respondents answer their types and forecast their peer posteriors, no type gains in interim
expected score by any answer `b` and any forecast `y` in the simplex. -/
def TruthfulBayesNash (α : ℝ) : Prop :=
  ∀ a b (y : K → ℝ), IsSimplex y →
    interimScore M α id M.peerPosterior a b y ≤
      interimScore M α id M.peerPosterior a a (M.peerPosterior a)

/-- Collective truth-telling is a strict Bayesian Nash equilibrium of the limiting game: when the
other respondents answer their types and forecast their peer posteriors, every report `(b, y)`
of type `a` with `y` in the simplex and (`b ≠ a` or `y ≠ peerPosterior a`) has strictly lower
interim expected score than the truthful report `(a, peerPosterior a)`. -/
def StrictTruthfulBayesNash (α : ℝ) : Prop :=
  ∀ a b (y : K → ℝ), IsSimplex y → (b ≠ a ∨ y ≠ M.peerPosterior a) →
    interimScore M α id M.peerPosterior a b y <
      interimScore M α id M.peerPosterior a a (M.peerPosterior a)

/-- When the others answer their types and forecast their peer posteriors, for every `α`, every
answer `b`, and every forecast `y` with `y k > 0` for all `k`, the interim score is the finite
value `expectedInformationScore M a b + α * expectedPredictionScore M a y`. -/
theorem interimScore_truthful_of_pos (α : ℝ) (a b : K) (y : K → ℝ) (hy : ∀ k, 0 < y k) :
    interimScore M α id M.peerPosterior a b y =
      ((expectedInformationScore M a b + α * expectedPredictionScore M a y : ℝ) : EReal) := by
  unfold interimScore
  simp_rw [answerFreq_id]
  rw [Finset.sum_congr rfl fun ω _ => by
    rw [score_of_pos α _ _ b y (M.lik_pos ω) hy, ← EReal.coe_mul], ← EReal.coe_finsetSum]
  congr 1
  unfold expectedInformationScore expectedPredictionScore truthfulLogGeo
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- When the others answer their types and forecast their peer posteriors, if `α > 0` and
`y k = 0` for some answer `k`, the interim score is `⊥`, whatever the answer `b`. No condition
on `y` is needed besides `y k = 0`. -/
theorem interimScore_truthful_eq_bot {α : ℝ} (hα : 0 < α) (a b : K) (y : K → ℝ)
    (k : K) (hyk : y k = 0) :
    interimScore M α id M.peerPosterior a b y = ⊥ := by
  have := M.nonempty_state
  have hsimp : ∀ ω, IsSimplex (M.lik ω) := fun ω =>
    (isSimplex_iff _).mpr ⟨fun k => (M.lik_pos ω k).le, M.lik_sum ω⟩
  have ω : Ω := Classical.arbitrary Ω
  change ERealScoringRule.expectedScore Ω
    (fun _ ω => score α (answerFreq (M.lik ω) id) (logGeoMean (M.lik ω) M.peerPosterior) b y)
    (M.statePosterior a) (M.statePosterior a) = ⊥
  rw [ERealScoringRule.expectedScore_eq_bot_iff Ω _ _ _ (M.isSimplex_statePosterior a)]
  refine ⟨ω, M.statePosterior_pos a ω, ?_⟩
  rw [answerFreq_id]
  exact score_eq_bot hα _ _ b y (hsimp ω) k (M.lik_pos ω k) hyk

/-- When everyone reports truthfully, for every `α` the interim score of type `a` is the finite
value `expectedInformationScore M a a + α * expectedPredictionScore M a (peerPosterior a)`. -/
theorem interimScore_truthful_self (α : ℝ) (a : K) :
    interimScore M α id M.peerPosterior a a (M.peerPosterior a) =
      ((expectedInformationScore M a a +
        α * expectedPredictionScore M a (M.peerPosterior a) : ℝ) : EReal) :=
  interimScore_truthful_of_pos M α a a _ (M.peerPosterior_pos a)

/-- Prelec 2004, Theorem T1: for every `α > 0`, collective truth-telling is a Bayesian Nash
equilibrium of the limiting game. -/
theorem truthfulBayesNash {α : ℝ} (hα : 0 < α) : TruthfulBayesNash M α := by
  intro a b y hy
  have hy0 : ∀ k, 0 ≤ y k := ((isSimplex_iff y).mp hy).1
  by_cases hpos : ∀ k, 0 < y k
  · rw [interimScore_truthful_of_pos M α a b y hpos, interimScore_truthful_self,
      EReal.coe_le_coe_iff, ← sub_nonneg]
    have hI := informationGap_nonneg M a b
    have hP : 0 ≤ expectedPredictionScore M a (M.peerPosterior a) -
        expectedPredictionScore M a y := by
      rw [predictionGap_eq M a y hpos]
      exact (kl_nonneg_and_pos _ _ (M.isSimplex_peerPosterior a) hy (M.peerPosterior_pos a)
        hpos).1
    nlinarith
  · simp only [not_forall, not_lt] at hpos
    obtain ⟨k, hk⟩ := hpos
    rw [interimScore_truthful_eq_bot M hα a b y k (le_antisymm hk (hy0 k))]
    exact bot_le

/-- Strict version of Prelec 2004, Theorem T1: for every `α > 0`, if `statePosterior` is
injective (distinct types have distinct state posteriors, as the source assumes), every
deviation from truth-telling strictly lowers the interim expected score. -/
theorem strictTruthfulBayesNash {α : ℝ} (hα : 0 < α)
    (hdist : Function.Injective M.statePosterior) : StrictTruthfulBayesNash M α := by
  intro a b y hy hdev
  have hy0 : ∀ k, 0 ≤ y k := ((isSimplex_iff y).mp hy).1
  by_cases hpos : ∀ k, 0 < y k
  · rw [interimScore_truthful_of_pos M α a b y hpos, interimScore_truthful_self,
      EReal.coe_lt_coe_iff, ← sub_pos]
    have hPkl := kl_nonneg_and_pos _ _ (M.isSimplex_peerPosterior a) hy
      (M.peerPosterior_pos a) hpos
    have hP : 0 ≤ expectedPredictionScore M a (M.peerPosterior a) -
        expectedPredictionScore M a y := by
      rw [predictionGap_eq M a y hpos]
      exact hPkl.1
    rcases hdev with hb | hyne
    · have hI := informationGap_pos M a b fun h => hb (hdist h).symm
      nlinarith
    · have hI := informationGap_nonneg M a b
      have hP' : 0 < expectedPredictionScore M a (M.peerPosterior a) -
          expectedPredictionScore M a y := by
        rw [predictionGap_eq M a y hpos]
        exact hPkl.2 hyne
      nlinarith
  · simp only [not_forall, not_lt] at hpos
    obtain ⟨k, hk⟩ := hpos
    rw [interimScore_truthful_eq_bot M hα a b y k (le_antisymm hk (hy0 k)),
      interimScore_truthful_self]
    exact EReal.bot_lt_coe _

/-- If the model is stochastically relevant (`peerPosterior` is injective), collective
truth-telling is a strict Bayesian Nash equilibrium of the limiting game for every `α > 0`. -/
theorem strictTruthfulBayesNash_of_stochasticallyRelevant {α : ℝ} (hα : 0 < α)
    (h : M.StochasticallyRelevant) : StrictTruthfulBayesNash M α :=
  strictTruthfulBayesNash M hα (M.statePosterior_injective_of_stochasticallyRelevant h)

end MathlibExt.GameTheory.BayesianTruthSerum
