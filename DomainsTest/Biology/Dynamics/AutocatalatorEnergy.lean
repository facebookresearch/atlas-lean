/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AutocatalatorEnergy
import Mathlib.Tactic.NormNum

/-! # Energy and periodicity in the lifted autocatalator -/

open Domains.Biology.Dynamics.LiftedLotkaVolterraAutocatalator

private def sample : Params := ⟨1, 2, 3, 4⟩

example : sample.liftedField (6, 4, 9 / 2) = 0 := by
  apply ((sample.positive_ray (by decide) (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (6, 4, 9 / 2)).mpr ?_).2
  exact ⟨6, by norm_num, by norm_num [sample]⟩

example : sample.volterra 1 (sample.equilibrium 1) < sample.volterra 1 (1, 1) := by
  have h := (sample.volterra_minimum (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num : (0 : ℝ) < 1) (by norm_num [sample, Params.delta])).2
      (1, 1) (by norm_num [positiveClass])
  exact h.1.lt_of_ne fun he => (by norm_num [sample, Params.equilibrium, Params.delta] :
    ((1, 1) : ℝ × ℝ) ≠ sample.equilibrium 1) (h.2.mp he.symm)

example {γ : ℝ → ℝ × ℝ} (h : IsIntegralCurveAt γ (fun _ => sample.field 1) 0)
    (hq : γ 0 = (1, 1)) : HasDerivAt (fun t => sample.volterra 1 (γ t)) (-1 / 3) 0 := by
  have hd := sample.volterra_derivative (by norm_num [sample]) (by norm_num [sample])
    (by norm_num : (1 : ℝ) ≠ 0) h (by rw [hq]; norm_num [positiveClass])
  exact hd.congr_deriv (by rw [hq]; norm_num [sample, Params.equilibrium])

-- Equal rates give zero derivative throughout the physical domain.
example {p : Params} (hp : 0 < p.κ₂) (he : p.κ₂ = p.κ₃) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : IsIntegralCurveAt γ (fun _ => p.field 2) t) (hq : γ t ∈ positiveClass 2) :
    HasDerivAt (fun s => p.volterra 2 (γ s)) 0 t := by
  exact (p.volterra_derivative hp.ne' (he ▸ hp.ne') (by norm_num : (2 : ℝ) ≠ 0) h hq).congr_deriv
    (by rw [he, sub_self, mul_zero, zero_mul])

-- Negative classes are covered by the obstruction too.
example {γ : ℝ → ℝ × ℝ} (h : IsIntegralCurve γ (fun _ => sample.field (-1)))
    (hq : ∀ t, γ t ∈ positiveClass (-1)) (hp : Function.Periodic γ 5) (t : ℝ) : γ t = γ 0 := by
  by_contra hn
  have he := sample.periodic_rates (by norm_num [sample]) (by norm_num [sample])
    (by norm_num : (-1 : ℝ) ≠ 0) h hq (by norm_num) hp ⟨t, hn⟩
  norm_num [sample] at he
