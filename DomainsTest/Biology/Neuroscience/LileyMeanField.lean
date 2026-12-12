/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.LileyMeanField
import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

/-!
# Tests for the Liley mean field model of the EEG

Witnesses for the declarations of `Domains.Biology.Neuroscience.LileyMeanField` with the
parameters `per = 1`, `ν = 500`, `τ = F = σ = 1`, `μ = 0`, `V_EX = 1`, `V_IX = -1`,
`γ_EE = γ_EI = 500`, `γ_IE = γ_II = 100`, `Υ = 1`, `N = M = 1` and `Λ = 1/2`:

* the parameters are in their ranges, the firing rate is in `(0, 1)`, and the parameters are in the
  ranges of Table 1 of the source used for the absorbing sets;
* `θ = 0.01` satisfies the hypotheses `AbsorbingHyp` of the absorbing sets;
* the zero state has norm `0`;
* the states with `v = 0`, `i = 0`, `∂ₜ i = 0`, `∂ₜ w = 0` and a constant `w ≥ 0` are in the wave
  region `D_w⁰` and in `D_Bio`; for the wave region, constants are the only elements.
-/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.Neuroscience.LileyMeanField

namespace DomainsTest.Biology.Neuroscience.LileyMeanField

/-- The parameters of the test. -/
noncomputable def params : Params where
  per := 1
  ν := 500
  τ _ := 1
  F _ := 1
  σ _ := 1
  μ _ := 0
  V Y _ := if Y = 0 then 1 else -1
  γ Y _ := if Y = 0 then 500 else 100
  Υ _ _ := 1
  N _ _ := 1
  M _ := 1
  Λ _ := 1 / 2

example : params.IsValid where
  per_pos := by norm_num [params]
  ν_pos := by norm_num [params]
  pop_pos _ := by norm_num [params]
  syn_pos Y _ := by fin_cases Y <;> norm_num [params]
  cort_pos _ := by norm_num [params]
  V_sign _ := by norm_num [params]

example (u : ℝ) : 0 < params.f 0 u ∧ params.f 0 u < 1 :=
  have hp : params.IsValid :=
    { per_pos := by norm_num [params]
      ν_pos := by norm_num [params]
      pop_pos _ := by norm_num [params]
      syn_pos Y _ := by fin_cases Y <;> norm_num [params]
      cort_pos _ := by norm_num [params]
      V_sign _ := by norm_num [params] }
  ⟨Params.f_pos hp 0 u, by simpa [params] using Params.f_lt hp 0 u⟩

example : params.InTable1Ranges := by
  norm_num [Params.InTable1Ranges, params]

example : params.AbsorbingHyp 0.01 :=
  Params.absorbingHyp_of_ranges (by norm_num [Params.InTable1Ranges, params]) (by norm_num)
    (by norm_num)

example : State.zero.enorm 1 = 0 :=
  State.enorm_zero 1

/-- A nonzero constant has weak first derivatives `0` on the whole plane. -/
theorem isWeakDerivOn_const_single (c : ℝ) (j : Fin 2) :
    IsWeakDerivOn (univ : Set (E 2)) (Pi.single j 1) (fun _ => c) fun _ => 0 := by
  refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn _,
    continuous_const.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  rw [Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.mixedDeriv_single, integral_const_mul,
    Domains.Biology.CancerGenomics.CahnHilliardDarcySolute.integral_partialDeriv_eq_zero hψ j]
  simp

/-- The state with `v = 0`, `i = 0`, `∂ₜ i = 0`, `w ≡ c` and `∂ₜ w = 0`. -/
def constState (c : ℝ) : State where
  v _ := 0
  i _ _ := 0
  di _ _ := 0
  w _ _ := c
  dw _ := 0

theorem constState_waveRegion (c : ℝ) (hc : 0 ≤ c) :
    waveRegion params (constState c).w (constState c).dw := by
  intro Y
  refine ⟨fun _ => c, fun _ _ => 0, fun _ _ => rfl, ae_of_all _ fun _ => rfl,
    fun j => isWeakDerivOn_const_single c j, ⟨|c|, ae_of_all _ fun _ => ?_⟩,
    ae_of_all _ fun _ => ?_, ae_of_all _ fun _ t _ => ae_of_all _ fun _ => ?_⟩
  · simp [constState]
  · simp [constState, params]
    positivity
  · simpa using hc

example (c : ℝ) (hc : 0 ≤ c) : bioRegion params (constState c) :=
  ⟨fun _ => memSobolevOn_zero 0 2 _,
    ⟨fun _ _ => ⟨memSobolevOn_zero 0 2 _, memSobolevOn_zero 0 2 _⟩,
      fun _ _ => ae_of_all _ fun _ => by simp [constState]⟩, constState_waveRegion c hc⟩

end DomainsTest.Biology.Neuroscience.LileyMeanField
