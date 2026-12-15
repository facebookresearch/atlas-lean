/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Package
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Compensated

/-!
# Helpers for the pathwise control

Draft. Exponent bounds from size bounds, the clock mean as a constant, and good initial states
from size, discrete-Lipschitz and upper bounds.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Process MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace ControlHelp

variable {m : ℕ+}

theorem le_exponent_of_rpow_le {K n : ℕ} (hK : 1 < K) {a : ℝ} (h : (K : ℝ) ^ a ≤ n) :
    a ≤ exponent K n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hpos : (0 : ℝ) < (K : ℝ) ^ a := Real.rpow_pos_of_pos hK0 a
  rw [Pathwise.exponent_eq_log_div, le_div_iff₀ hlogK]
  have := Real.log_le_log hpos h
  rwa [Real.log_rpow hK0] at this

/-- The clock mean `E[min (E, 1)]` for `E ~ Exp(1)`. -/
noncomputable def c₀ : ℝ := ∫ x, min (max x 0) 1 ∂expMeasure 1

theorem clockMean_eq {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (P : S → PMF S) : ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P = c₀ := by
  unfold c₀
  rw [← Compensated.map_snd_stepMeasure (P := P), integral_map measurable_snd.aemeasurable
    (by fun_prop)]

theorem c₀_pos : 0 < c₀ := by
  have h := Compensated.clockMean_pos (P := fun _ : Unit => PMF.pure ())
  rwa [clockMean_eq] at h

/-- **Good initial states.** -/
theorem init_of {K : ℕ} (hK : 1 < K) {a a₁ M L' Bmax A : ℝ} {x : Population m}
    (h2 : (2 : ℝ) ≤ (K : ℝ) ^ a) (haa : a ≤ a₁) (hBM : Bmax ≤ M) (hAL : A ≤ L') (hA : 0 ≤ A)
    (hsize : ∀ i, (K : ℝ) ^ a₁ ≤ x i)
    (hlip : ∀ i j, i ≠ j → |exponent K (x i) - exponent K (x j)| ≤ A * dist (trait m i) (trait m j))
    (hB : ∀ i, exponent K (x i) ≤ Bmax) :
    Package.Init K m a a₁ M L' Bmax A x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK.le
  have hxa : ∀ i, a₁ ≤ exponent K (x i) := fun i => le_exponent_of_rpow_le hK (hsize i)
  have hlip' : ∀ i j, |exponent K (x i) - exponent K (x j)| ≤ A * dist (trait m i) (trait m j) :=
    fun i j => by
      rcases eq_or_ne i j with h | h
      · rw [h, sub_self, abs_zero]; exact mul_nonneg hA dist_nonneg
      · exact hlip i j h
  have hδ : ∀ i, dist (trait m (i + 1)) (trait m i) ≤ spacing m := fun i => by
    rw [Slopes.dist_trait_add]; exact Chain.abs_rep_trait_one_le
  have hδ' : ∀ i, dist (trait m (i - 1)) (trait m i) ≤ spacing m := fun i => by
    rw [sub_eq_add_neg, Slopes.dist_trait_add]; exact Chain.abs_rep_trait_neg_one_le
  have hsp : 0 < spacing m := by unfold spacing; positivity
  refine ⟨⟨fun j => ?_, fun j => haa.trans (hxa j), fun j => (hB j).trans hBM, fun j ℓ => ?_⟩,
    hxa, hB, fun i => ?_, fun i => ?_⟩
  · have := (h2.trans (Real.rpow_le_rpow_of_exponent_le hK1 haa)).trans (hsize j)
    exact_mod_cast this
  · have h := (abs_le.1 (hlip' (j + ℓ) j)).2
    rw [Slopes.dist_trait_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right hAL (abs_nonneg _))
  · rw [div_le_iff₀ hsp]
    have h := (abs_le.1 (hlip' (i + 1) i)).2
    nlinarith [hδ i, mul_le_mul_of_nonneg_left (hδ i) hA]
  · rw [div_le_iff₀ hsp]
    have h := (abs_le.1 (hlip' (i - 1) i)).2
    nlinarith [hδ' i, mul_le_mul_of_nonneg_left (hδ' i) hA]

end ControlHelp

end WantedExt.Biology.HamiltonJacobiLimitWanted
