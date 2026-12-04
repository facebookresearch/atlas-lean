/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.PopulationSizeRescaling

/-! Tests for population-size rescaling: the theorem's hypotheses hold for the parameters of
Dabi and Schrider's main simulations; the neutral fixation probability of a new mutant is
recovered by dividing by `Q`; a time in generations, such as the Kimura–Ohta mean absorption
time, is divided by `Q`; and for `Q = 2` and `a ≠ 0` the substitution-rate factor is
`(1 + e^{-2a}) / 2`, which tends to `1` as `a → 0` but differs from `1` at `a = 1`. -/

open Real Filter
open scoped Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.PopulationSizeRescaling

open Domains.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion

/-- Dabi and Schrider's main simulations, `N = 10000` and mutation and recombination rates
`1.2 × 10⁻⁸`, rescaled by `Q = 10`: `θ` and `ρ` are unchanged and `2N' = 2000`. -/
example :
    4 * ((10000 : ℝ) / 10) * (10 * (12 / 10 ^ 9)) = 4 * 10000 * (12 / 10 ^ 9) ∧
      4 * ((10000 : ℝ) / 10) * (10 * (12 / 10 ^ 9)) = 4 * 10000 * (12 / 10 ^ 9) ∧
      2 * ((10000 : ℝ) / 10) = 2000 := by
  have h := wrightFisher_populationSizeRescaling (N := 10000) (μ := 12 / 10 ^ 9) (s := 0)
    (r := 12 / 10 ^ 9) (Q := 10) (by norm_num) (by norm_num) rfl rfl rfl rfl
  refine ⟨h.1.1.1, h.1.1.2.2.1, ?_⟩
  rw [h.2.1.1]
  norm_num

/-- The neutral case of item 3, as Dabi and Schrider illustrate it: for `N > 0` and `Q > 1`, a
new neutral mutant fixes with probability `Q / (2N)` in the rescaled model, and dividing by `Q`
recovers the original `1 / (2N)`. -/
example {N Q : ℝ} (hN : 0 < N) (hQ : 1 < Q) :
    kimuraFixation (2 * (N / Q) * (Q * 0)) (1 / (2 * (N / Q))) / Q = 1 / (2 * N) := by
  have h := (wrightFisher_populationSizeRescaling (μ := 0) (s := 0) (r := 0) hN hQ rfl rfl rfl
    rfl).2.2.1
  rw [mul_zero, mul_zero, kimuraFixation_neutral, h]
  field_simp

/-- Item 2 for the Kimura–Ohta neutral mean absorption time: for `N > 0` and `Q > 1`,
`2N T(x)` generations become `2N T(x) / Q` generations of the rescaled run. -/
example {N Q : ℝ} (hN : 0 < N) (hQ : 1 < Q) (x : ℝ) :
    2 * (N / Q) * meanAbsorptionTime x = 2 * N * meanAbsorptionTime x / Q :=
  ((wrightFisher_populationSizeRescaling (μ := 0) (s := 0) (r := 0) hN hQ rfl rfl rfl
    rfl).2.1.2 _).1

/-- For `Q = 2` and `a ≠ 0`, the substitution-rate factor is `(1 + e^{-2a}) / 2`. -/
theorem rescalingFactor_two {a : ℝ} (ha : a ≠ 0) :
    (1 - exp (-(2 * 2 * a))) / (2 * (1 - exp (-(2 * a)))) = (1 + exp (-(2 * a))) / 2 := by
  have h1 : 1 - exp (-(2 * a)) ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, exp_eq_one_iff]
    exact fun h => ha (by linarith)
  have hsq : exp (-(2 * 2 * a)) = exp (-(2 * a)) ^ 2 := by
    rw [← exp_nat_mul]
    ring_nf
  rw [hsq]
  field_simp
  ring

/-- The `if` direction: for `Q = 2` the factor `(1 + e^{-2a}) / 2` tends to `1` as `a → 0`. -/
example : Tendsto (fun a : ℝ => (1 + exp (-(2 * a))) / 2) (𝓝[≠] 0) (𝓝 1) := by
  have h := (wrightFisher_populationSizeRescaling (N := 1) (μ := 0) (s := 0) (r := 0) (Q := 2)
    one_pos one_lt_two rfl rfl rfl rfl).2.2.2.2.2 (𝓝[≠] 0) self_mem_nhdsWithin
  have h2 : Tendsto (fun a : ℝ => (2 : ℝ) * a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul (2 : ℝ)).tendsto 0
  refine (h.2 (h2.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact rescalingFactor_two ha

/-- The `only if` direction: for `Q = 2` and the fixed selection coefficient `a = 1`, `Q a` does
not tend to `0`, so the factor, `(1 + e^{-2}) / 2` by `rescalingFactor_two`, is not `1`. -/
example : (1 - exp (-(2 * 2 * 1))) / (2 * (1 - exp (-(2 * 1)))) ≠ (1 : ℝ) := by
  intro h1
  have h := (wrightFisher_populationSizeRescaling (N := 1) (μ := 0) (s := 0) (r := 0) (Q := 2)
    one_pos one_lt_two rfl rfl rfl rfl).2.2.2.2.2 (pure 1) (by simp)
  have hf : Tendsto (fun a : ℝ => (1 - exp (-(2 * 2 * a))) / (2 * (1 - exp (-(2 * a)))))
      (pure 1) (𝓝 1) := by
    have := tendsto_pure_nhds (fun a : ℝ => (1 - exp (-(2 * 2 * a))) /
      (2 * (1 - exp (-(2 * a))))) 1
    rwa [h1] at this
  have h0 := tendsto_nhds_unique (tendsto_pure_nhds (fun a : ℝ => (2 : ℝ) * a) 1) (h.1 hf)
  norm_num at h0

end DomainsTest.Biology.PopulationGenetics.Diffusion.PopulationSizeRescaling
