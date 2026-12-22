/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SynapticKernel

/-! Tests: synaptic kernel closed forms, peak times and maxima on concrete instances. -/

namespace DomainsTest.Biology.SynapticKernel

open Filter Topology
open WantedExt.Biology.SynapticKernel

/-- Peak time at `τr = 1`, `τd = 2`: `2 * log 2`. -/
example : biexpPeak 1 2 = 2 * Real.log 2 := by
  unfold biexpPeak
  norm_num

/-- Peak time at `τr = 2`, `τd = 1`: also `2 * log 2`. -/
example : biexpPeak 2 1 = 2 * Real.log 2 := by
  have h2 : (1 : ℝ) / 2 = 2⁻¹ := one_div 2
  unfold biexpPeak
  rw [h2, Real.log_inv]
  have e : (2 : ℝ) * 1 / (1 - 2) = -2 := by norm_num
  rw [e]
  ring

/-- Peak positivity at `τr = 1`, `τd = 2`. -/
example : 0 < biexpPeak 1 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpeak, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hpeak

/-- Peak positivity at `τr = 2`, `τd = 1`. -/
example : 0 < biexpPeak 2 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hpeak, -, -⟩ :=
    synaptic_biexponential_alpha.1 2 1 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hpeak

/-- Kernel at `t = 0` vanishes: `biexpKernel 3 1 2 0 = 0`. -/
example : biexpKernel 3 1 2 0 = 0 := by
  obtain ⟨-, -, -, -, hker0, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hker0

/-- Strict positivity at `t = 1` for `τr = 1 < τd = 2`. -/
example : 0 < biexpKernel 3 1 2 1 := by
  obtain ⟨-, -, -, -, -, -, hpos, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hpos 1 (by norm_num)

/-- Strict positivity at `t = 1` for `τd = 1 < τr = 2`. -/
example : 0 < biexpKernel 3 2 1 1 := by
  obtain ⟨-, -, -, -, -, -, hpos, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 2 1 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hpos 1 (by norm_num)

/-- Integrability of the bi-exponential kernel on `[0, ∞)`. -/
example : MeasureTheory.IntegrableOn (biexpKernel 3 1 2) (Set.Ici 0) := by
  obtain ⟨-, -, -, -, -, -, -, hint, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hint

/-- Total charge `3` of the bi-exponential kernel. -/
example : ∫ t in Set.Ici 0, biexpKernel 3 1 2 t = 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, hvale, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hvale

/-- The kernel at `t = 1` is below its peak value. -/
example : biexpKernel 3 1 2 1 ≤ biexpKernel 3 1 2 (biexpPeak 1 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmax, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hmax 1 (by norm_num)

/-- Uniqueness of the bi-exponential maximizer. -/
example : ∀ t : ℝ, 0 < t →
    biexpKernel 3 1 2 t = biexpKernel 3 1 2 (biexpPeak 1 2) → t = biexpPeak 1 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmaxuniq⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hmaxuniq

/-- The synaptic input ODE at `t = 1`, `A = 3`, `τr = 1`. -/
example : HasDerivAt (synInput 3 1) (-(synInput 3 1 1) / 1) 1 := by
  obtain ⟨-, hsyn, -, -, -, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hsyn 1 (by norm_num)

/-- The bi-exponential kernel ODE at `t = 1`. -/
example : HasDerivAt (biexpKernel 3 1 2)
    ((-(biexpKernel 3 1 2 1) + synInput 3 1 1) / 2) 1 := by
  obtain ⟨-, -, hker, -, -, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hker 1 (by norm_num)

/-- Uniqueness of the filter solution at `τr = 1`, `τd = 2`, `A = 3`. -/
example : ∀ (u g : ℝ → ℝ), (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / 1) t) →
    (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / 2) t) →
    u 0 = 3 / 1 → g 0 = 0 → ∀ t : ℝ, 0 ≤ t → g t = biexpKernel 3 1 2 t := by
  obtain ⟨-, -, -, -, -, huniq, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact huniq

/-- Closed-form identification at `τr = 1`, `τd = 2`, `A = 3`. -/
example : ∀ t : ℝ, biexpKernel 3 1 2 t =
    MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
      1 (3 / 2) (1 / 1) (1 / 2) t := by
  obtain ⟨hid, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.1 1 2 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  exact hid

/-- Alpha kernel at `t = 0` vanishes: `alphaKernel 3 2 0 = 0`. -/
example : alphaKernel 3 2 0 = 0 := by
  obtain ⟨-, -, -, -, hker0, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hker0

/-- Total charge `3` of the alpha kernel. -/
example : ∫ t in Set.Ici 0, alphaKernel 3 2 t = 3 := by
  obtain ⟨-, -, -, -, -, -, -, hvale, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hvale

/-- Alpha peak value `3 / (e * 2)` at `τ = 2`. -/
example : alphaKernel 3 2 2 = 3 / (Real.exp 1 * 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpeak, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hpeak

/-- The alpha peak value is positive. -/
example : 0 < alphaKernel 3 2 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, hpeak, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  rw [hpeak]
  exact div_pos (by norm_num) (mul_pos (Real.exp_pos _) (by norm_num))

/-- The alpha kernel at `t = 1` is below its peak value at `τ = 2`. -/
example : alphaKernel 3 2 1 ≤ alphaKernel 3 2 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmax, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hmax 1 (by norm_num)

/-- Uniqueness of the alpha maximizer at `τ = 2`. -/
example : ∀ t : ℝ, 0 ≤ t → alphaKernel 3 2 t = alphaKernel 3 2 2 → t = 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmaxuniq, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hmaxuniq

/-- The synaptic input ODE at `t = 2`, `A = 3`, `τ = 2`. -/
example : HasDerivAt (synInput 3 2) (-(synInput 3 2 2) / 2) 2 := by
  obtain ⟨-, hsyn, -, -, -, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hsyn 2 (by norm_num)

/-- The alpha kernel ODE at `t = 2`. -/
example : HasDerivAt (alphaKernel 3 2)
    ((-(alphaKernel 3 2 2) + synInput 3 2 2) / 2) 2 := by
  obtain ⟨-, -, hker, -, -, -, -, -, -, -, -, -⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hker 2 (by norm_num)

/-- Confluent limit at `t = 1`: bi-exponential kernels converge to the alpha kernel. -/
example : Filter.Tendsto (fun s => biexpKernel 3 s 2 1) (nhdsWithin 2 {s | s ≠ 2})
    (nhds (alphaKernel 3 2 1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlim⟩ :=
    synaptic_biexponential_alpha.2 3 2 (by norm_num) (by norm_num)
  exact hlim 1 (by norm_num)

end DomainsTest.Biology.SynapticKernel
