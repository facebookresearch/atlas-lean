/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MosquitoAbundance

/-!
# Tests for the immigration–death model of mosquito abundance

A non-vacuity witness for `immigrationDeath_fadeout`: for recruitment rate `2` and mortality `1`,
the laws with masses `ProbabilityTheory.immigrationDeathLaw 2 1 m₀ t` satisfy its hypotheses, for
every initial number `m₀` of adults. The theorem then gives, for these laws, the Poisson generating
function at every time when `m₀ = 0`, the exact mass `e^{-1} / 2` of the empty state at time
`log 2` when `m₀ = 1`, the Poisson limit with mean `2`, the fadeout limit `e^{-2}` and the
reproduction number at the equilibrium mean.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace DomainsTest.Biology.Epidemiology.MosquitoAbundance

open Domains.Biology.Epidemiology.MosquitoAbundance

-- The laws with masses `immigrationDeathLaw 2 1 m₀ t` at times `t ≥ 0`, and the point mass at
-- `m₀` at negative times.
private noncomputable def witnessLaw (m₀ : ℕ) (t : ℝ) : ProbabilityMeasure ℕ :=
  ⟨Measure.sum fun n => ENNReal.ofReal (immigrationDeathLaw 2 1 m₀ (max t 0) n) • Measure.dirac n,
    (hasSum_immigrationDeathLaw 2 1 m₀ (max t 0)).isProbabilityMeasure_sum_dirac
      fun n => immigrationDeathLaw_nonneg (by norm_num) one_pos (le_max_right t 0) m₀ n⟩

-- The masses of the witness laws.
private lemma witnessLaw_apply (m₀ : ℕ) (t : ℝ) (n : ℕ) :
    (witnessLaw m₀ t {n} : ℝ) = immigrationDeathLaw 2 1 m₀ (max t 0) n := by
  rw [witnessLaw, ProbabilityMeasure.mk_apply, Measure.sum_smul_dirac_singleton,
    ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal
      (immigrationDeathLaw_nonneg (by norm_num) one_pos (le_max_right t 0) m₀ n)]

-- The witness laws solve the forward equations with recruitment rate `2` and mortality `1`.
private lemma witnessLaw_forward (m₀ : ℕ) :
    IsImmigrationDeathForward 2 1 m₀ fun t n => (witnessLaw m₀ t {n} : ℝ) where
  initial n := by rw [witnessLaw_apply, max_self, immigrationDeathLaw_time_zero]
  hasDerivWithinAt n t ht := by
    have hpt : (fun k => (witnessLaw m₀ t {k} : ℝ)) = immigrationDeathLaw 2 1 m₀ t := by
      funext k
      rw [witnessLaw_apply, max_eq_left ht]
    change HasDerivWithinAt (fun s => (witnessLaw m₀ s {n} : ℝ))
      (immigrationDeathFlow 2 1 (fun k => (witnessLaw m₀ t {k} : ℝ)) n) (Set.Ici 0) t
    rw [hpt]
    refine ((isImmigrationDeathForward_immigrationDeathLaw one_ne_zero 2 m₀).hasDerivWithinAt
      n t ht).congr (fun s hs => ?_) ?_
    · rw [witnessLaw_apply, max_eq_left (Set.mem_Ici.1 hs)]
    · rw [witnessLaw_apply, max_eq_left ht]

/-- With no adults at time `0`, the generating function is the Poisson one with mean
`2 (1 - e^{-t})` at every time `t ≥ 0`. -/
example (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∫ n, z ^ n ∂(witnessLaw 0 t : Measure ℕ) =
      Complex.exp (2 * (z - 1) * (1 - Real.exp (-t))) := by
  simpa using (immigrationDeath_fadeout (lam := fun _ _ => 2) (mu := fun _ => 1)
    (fun _ _ => two_pos) (fun _ => one_pos) 0 0 0 (witnessLaw 0) (witnessLaw_forward 0)).1 t ht z hz

/-- With one adult at time `0`, the generating function at `z = 0` gives the probability
`(1 - 1 / 2) e^{-1} = e^{-1} / 2` of no adults at time `log 2`, where `e^{-t} = 1 / 2`. -/
example : (witnessLaw 1 (Real.log 2) {0} : ℂ) = Complex.exp (-1) / 2 := by
  have h := (immigrationDeath_fadeout (lam := fun _ _ => 2) (mu := fun _ => 1)
    (fun _ _ => two_pos) (fun _ => one_pos) 0 0 1 (witnessLaw 1) (witnessLaw_forward 1)).1
      (Real.log 2) (Real.log_nonneg one_le_two) 0 (by simp)
  have hint : Integrable (fun n : ℕ => (0 : ℂ) ^ n) (witnessLaw 1 (Real.log 2) : Measure ℕ) :=
    Integrable.of_bound .of_discrete 1 (ae_of_all _ fun n => by
      rcases n with _ | n <;> simp)
  rw [integral_countable hint, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at h
  simp only [Real.exp_neg, one_mul, Real.exp_log two_pos, pow_zero,
    ProbabilityMeasure.measureReal_eq_coe_coeFn, Complex.real_smul, mul_one] at h
  rw [h]
  push_cast
  rw [show (2 : ℂ) / 1 * (0 - 1) * (1 - 2⁻¹) = -1 by norm_num]
  ring

/-- The witness laws converge weakly to the Poisson law with mean `2`, the probability of no adult
mosquitoes tends to `e^{-2}`, and with `κ = 3` the reproduction number at the equilibrium mean is
`(3 / 1) · 2 = 6`. -/
example (m₀ : ℕ) :
    Tendsto (witnessLaw m₀) atTop (𝓝 ⟨poissonMeasure (2 / 1 : ℝ).toNNReal, inferInstance⟩) ∧
      Tendsto (fun t => (witnessLaw m₀ t {0} : ℝ)) atTop (𝓝 (Real.exp (-2))) ∧
      3 * ∫ n, (n : ℝ) ∂poissonMeasure (2 / 1 : ℝ).toNNReal = 6 := by
  obtain ⟨-, h2, h3, h4⟩ := immigrationDeath_fadeout (lam := fun _ _ => 2) (mu := fun _ => 1)
    (fun _ _ => two_pos) (fun _ => one_pos) 0 0 m₀ (witnessLaw m₀) (witnessLaw_forward m₀)
  refine ⟨h2, by simpa using h3, ?_⟩
  have := h4 (fun _ => 3) 0 0
  norm_num at this ⊢
  linarith

end DomainsTest.Biology.Epidemiology.MosquitoAbundance
