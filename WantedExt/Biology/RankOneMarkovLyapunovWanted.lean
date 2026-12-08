/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.Birkhoff
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Rank-one mean matrices in a two-state Markov environment -/

@[expose] public section

namespace WantedExt.Biology.RankOneMarkovLyapunovWanted

open MeasureTheory
open scoped Matrix.Norms.Operator

/-- In state order 0,1 (environments 1,2), return entry (e,f) of the matrix with rows (1−s₁,s₁)
and (s₂,1−s₂). On the parameter range of Definition 2.3 these are the environmental transition
probabilities. -/
def environmentTransition (s₁ s₂ : ℝ) (e f : Fin 2) : ℝ :=
  if e = 0 then (if f = 0 then 1 - s₁ else s₁)
  else (if f = 0 then s₂ else 1 - s₂)

/-- At state 0 return s₂/(s₁+s₂); at state 1 return s₁/(s₁+s₂). Both values are zero if
s₁+s₂=0. On the parameter range of Definition 2.3 these are the stationary weights. -/
noncomputable def environmentWeight (s₁ s₂ : ℝ) (e : Fin 2) : ℝ :=
  if e = 0 then s₂ / (s₁ + s₂) else s₁ / (s₁ + s₂)

/-- The ordered product from generation 1 through generation `n`; the empty product is 1. -/
noncomputable def meanMatrixProduct {p : ℕ}
    (M : Fin 2 → Matrix (Fin p) (Fin p) ℝ) (i : ℕ → Fin 2) (n : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (List.ofFn (fun k : Fin n => M (i (k.val + 1)))).prod

/-- For a stationary two-state Markov environment with leaving probabilities
`s₁, s₂ ∈ (0, 1]` and `s₁ * s₂ < 1`, nonnegative rank-one mean offspring matrices
with positive individual traces and positive mixed-product trace have almost-sure Lyapunov
exponent (s₁+s₂)⁻¹[s₂ log t₁+s₁ log t₂+s₁s₂ log(t₁₂/(t₁t₂))], where in the paper's numbering
t₁=tr M(1), t₂=tr M(2), and t₁₂=tr(M(1)M(2)). The Markov law is specified by all finite-history
probabilities, including the stationary initial distribution. There are `p > 0` types,
the environment coordinates are measurable, and the matrix norm is the maximum absolute
row sum. The product starts at generation 1. For one type, the correction term vanishes
and the exponent equals the expectation of the logarithm of the scalar mean at time 0,
identified with its trace.

Source: J. Blath, F. Hermann and M. Slowik, "A branching process model for dormancy
and seed banks in randomly fluctuating environments", Journal of Mathematical Biology
(2021), article 17, Definition 2.3, Lemma 3.1 and Corollary 3.2,
https://doi.org/10.1007/s00285-021-01639-6. -/
public theorem_wanted rank_one_markov_lyapunov_exponent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₁_le : s₁ ≤ 1)
    (hs₂ : 0 < s₂) (hs₂_le : s₂ ≤ 1) (hs₁s₂ : s₁ * s₂ < 1)
    (I : ℕ → Ω → Fin 2) (hI_measurable : ∀ n, Measurable (I n))
    (hI_law : ∀ (n : ℕ) (i : ℕ → Fin 2),
      μ {ω | ∀ k ≤ n, I k ω = i k} =
        ENNReal.ofReal (environmentWeight s₁ s₂ (i 0) *
          ∏ k ∈ Finset.range n, environmentTransition s₁ s₂ (i k) (i (k + 1))))
    (p : ℕ) (hp : 0 < p) (M : Fin 2 → Matrix (Fin p) (Fin p) ℝ)
    (hM_nonnegative : ∀ e a b, 0 ≤ M e a b)
    (hM_rank : ∀ e, (M e).rank = 1)
    (hM_trace : ∀ e, 0 < Matrix.trace (M e))
    (hM_mixed_trace : 0 < Matrix.trace (M 0 * M 1)) :
    let correction := s₁ * s₂ / (s₁ + s₂) *
      Real.log (Matrix.trace (M 0 * M 1) /
        (Matrix.trace (M 0) * Matrix.trace (M 1)))
    let φ := s₂ / (s₁ + s₂) * Real.log (Matrix.trace (M 0)) +
      s₁ / (s₁ + s₂) * Real.log (Matrix.trace (M 1)) + correction
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => Real.log ‖meanMatrixProduct M (fun k => I k ω) n‖ / (n : ℝ))
      Filter.atTop (nhds φ)) ∧
    (p = 1 → correction = 0 ∧ φ = ∫ ω, Real.log (Matrix.trace (M (I 0 ω))) ∂μ)

end WantedExt.Biology.RankOneMarkovLyapunovWanted
