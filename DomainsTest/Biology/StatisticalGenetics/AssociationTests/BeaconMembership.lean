/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.BeaconMembership
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-! # Tests for `Domains.Biology.StatisticalGenetics.AssociationTests.BeaconMembership`

* A non-vacuity witness: on `ℕ → Bool` with the product of Bernoulli laws, the coordinates give
  measurable, `{0, 1}`-valued, independent answers that are no with any prescribed probability,
  so the hypotheses of `likelihoodRatioTest_reduces_to_yes_count` hold under both hypotheses.
* A concrete beacon with `D_N = 1/2` and `δ D_{N-1} = 1/4`: there `C = log (1/3) < 0`, three yes
  answers have log-likelihood ratio `3 log (2/3)`, the test `Λ₃ < t` is the count test with
  threshold `(t - 3 log 2) / log (1/3)`, two answers contain exactly one yes with probability
  `1/2` under `H₀`, and the normal threshold at level `1/20` has level tending to `1/20`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.StatisticalGenetics.BeaconMembership
open scoped unitInterval Topology

namespace DomainsTest.Biology.StatisticalGenetics.BeaconMembership

/-! ### A non-vacuity witness -/

/-- The answer recorded for a `Bool` coordinate: yes (`true`) is `1` and no (`false`) is `0`. -/
noncomputable def answer (b : Bool) : ℝ := if b then 1 else 0

theorem measurable_answer : Measurable answer := measurable_of_countable _

/-- Independent answers, each yes with probability `p`. -/
noncomputable abbrev answerLaw (p : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false p

/-- The answers are measurable. -/
theorem measurable_answer_apply (i : ℕ) : Measurable fun ω : ℕ → Bool => answer (ω i) :=
  measurable_answer.comp (measurable_pi_apply i)

/-- The answers are `0` or `1`. -/
theorem answer_eq_zero_or_one (i : ℕ) (ω : ℕ → Bool) : answer (ω i) = 0 ∨ answer (ω i) = 1 := by
  cases ω i <;> simp [answer]

/-- The answers are independent under `answerLaw p`. -/
theorem iIndepFun_answer (p : I) :
    iIndepFun (fun i (ω : ℕ → Bool) => answer (ω i)) (answerLaw p) :=
  iIndepFun_infinitePi (fun _ => measurable_answer)

/-- Under `answerLaw p` each answer is no with probability `1 - p`. -/
theorem answerLaw_no (p : I) (i : ℕ) :
    (answerLaw p).real {ω | answer (ω i) = 0} = 1 - p := by
  have hset : {ω : ℕ → Bool | answer (ω i) = 0} = (fun ω => ω i) ⁻¹' {false} := by
    ext ω
    cases h : ω i <;> simp [answer, h]
  rw [hset, ← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton false),
    Measure.infinitePi_map_eval]
  simp

/-! ### A concrete beacon: `D_N = 1/2`, `δ = 1/2`, `D_{N-1} = 1/2` -/

/-- Probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Probability `3/4`. -/
noncomputable def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Under `answerLaw half` an answer is no with probability `D_N = 1/2`. -/
theorem half_no (i : ℕ) : (answerLaw half).real {ω | answer (ω i) = 0} = 1 / 2 := by
  rw [answerLaw_no half i]
  simp only [half]
  norm_num

/-- Under `answerLaw threeQuarters` an answer is no with probability `δ D_{N-1} = 1/2 * 1/2`. -/
theorem threeQuarters_no (i : ℕ) :
    (answerLaw threeQuarters).real {ω | answer (ω i) = 0} = 1 / 2 * (1 / 2) := by
  rw [answerLaw_no threeQuarters i]
  simp only [threeQuarters]
  norm_num

-- The main theorem on the concrete beacon: `P₀` makes each answer yes with probability `1/2`,
-- `P₁` with probability `3/4`; the beacon has `N = 1`, `D = 1/2` everywhere and `δ = 1/2`.
local notation "concrete_main" => @likelihoodRatioTest_reduces_to_yes_count (ℕ → Bool) _
  (answerLaw half) (answerLaw threeQuarters) _ _ (fun i ω => answer (ω i))
  measurable_answer_apply answer_eq_zero_or_one (fun _ => 1 / 2) 1 (1 / 2)
  (iIndepFun_answer half) half_no (iIndepFun_answer threeQuarters) threeQuarters_no

/-- On the concrete beacon `C = log (1/3)`, and `C < 0`, as `δ D_{N-1} = 1/4 < 1/2 = D_N`. -/
example : Real.log (1 / 3 : ℝ) < 0 := by
  have hC := ((concrete_main.1 (by norm_num) (by norm_num)).2.2 (by norm_num)).1
  norm_num at hC
  exact hC

/-- Three yes answers: the log-likelihood ratio is `3 log (2/3)`, both from the sum of the
per-site terms and from `n B + C ∑ xᵢ = 3 log 2 + 3 log (1/3)`. -/
example :
    Real.log ((answerLaw half).real {ω | ∀ i < 3, answer (ω i) = 1} /
        (answerLaw threeQuarters).real {ω | ∀ i < 3, answer (ω i) = 1}) = 3 * Real.log (2 / 3) ∧
      Real.log ((answerLaw half).real {ω | ∀ i < 3, answer (ω i) = 1} /
        (answerLaw threeQuarters).real {ω | ∀ i < 3, answer (ω i) = 1}) =
        3 * Real.log 2 + Real.log (1 / 3) * 3 := by
  have h := (concrete_main.1 (by norm_num) (by norm_num)).1 3 (fun _ => 1)
    (fun _ _ => Or.inr rfl)
  norm_num [Finset.sum_range_succ] at h
  exact h

/-- Under `H₀`, two answers contain exactly one yes with probability `2 * 1/2 * 1/2 = 1/2`. -/
example : (answerLaw half).real {ω | ∑ i ∈ Finset.range 2, answer (ω i) = 1} = 1 / 2 := by
  have h := concrete_main.2.1 2 1
  norm_num at h
  exact h

/-- At level `1/20`, the test that rejects when `S_n > n/2 + z_{0.95} √(n/4)` has level tending
to `1/20` on the concrete beacon. -/
example : Tendsto (fun n : ℕ => (answerLaw half).real {ω | n * (1 - 1 / 2) +
      cdfQuantile (gaussianReal 0 1) (1 - 1 / 20) * Real.sqrt (n * (1 / 2) * (1 - 1 / 2)) <
        ∑ i ∈ Finset.range n, answer (ω i)}) atTop (𝓝 (1 / 20)) :=
  ((concrete_main.2.2 (1 / 20) (by norm_num) (by norm_num)).2 (by norm_num)).2

end DomainsTest.Biology.StatisticalGenetics.BeaconMembership
