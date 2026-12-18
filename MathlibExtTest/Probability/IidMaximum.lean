/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IidMaximum
import Mathlib.Tactic.NormNum

/-! # Finite and asymptotic checks for sample maxima -/

open MeasureTheory ProbabilityTheory Filter Topology MathlibExt.Probability.IidMaximumWanted

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

-- A one-element sample retains atoms at the threshold.
example (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ) :
    P.real {ω | ⨆ _i : Fin 1, Y ω ≤ t} = P.real {ω | Y ω ≤ t} := by
  have hi : iIndepFun (fun _ : Fin 1 => Y) P := iIndepFun.of_subsingleton
  simpa only [pow_one] using (iid_maximum_cdf P 1 le_rfl (fun _ => Y) (fun _ => hY)
    hi (fun _ => IdentDistrib.refl hY.aemeasurable)).1 t

-- P(X ≤ 11) = 1/2 gives 1/8 for three observations after shifting and scaling.
example (X : Fin 3 → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (he : ∀ i, IdentDistrib (X i) (X 0) P P) (h : P.real {ω | X 0 ω ≤ 11} = 1 / 2) :
    P.real {ω | ((⨆ i, X i ω) - 3) / 2 ≤ 4} = 1 / 8 := by
  rw [(iid_maximum_cdf P 3 (by decide) X hm hi he).2 3 2 (by norm_num) 4]
  norm_num [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, h]

variable (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
  (he : ∀ i, IdentDistrib (X i) (X 0) P P) (t : ℕ → ℝ)

include hm hi he

-- No restriction on initial cutoffs; a vanishing exceedance rate includes τ = 0.
example (h : ∀ᶠ n in atTop, P.real {ω | X 0 ω ≤ t n} = 1) :
    Tendsto (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) atTop (𝓝 1) := by
  have ht := iid_maximum_tendsto_exp_neg_iff P X hm hi he t 0 le_rfl
  rw [neg_zero, Real.exp_zero] at ht
  apply ht.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  simp [hn]

-- The converse recovers the exceedance rate from the limiting maximum law.
example (h : Tendsto (fun n : ℕ => P.real {ω | ⨆ i : Fin n, X i ω ≤ t n}) atTop
    (𝓝 (Real.exp (-2)))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - P.real {ω | X 0 ω ≤ t n})) atTop (𝓝 2) :=
  (iid_maximum_tendsto_exp_neg_iff P X hm hi he t 2 (by norm_num)).mp h
