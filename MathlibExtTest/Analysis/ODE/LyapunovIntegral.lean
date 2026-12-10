/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LyapunovIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for Volterra-type Lyapunov integrals

For `φ = id`, which is continuous, positive and strictly increasing on `(0, ∞)`:

* `lyapunovIntegral id 1 2 = 1 - log 2`, from the closed form `x - a - a log (x / a)`;
* `x - 1 - log x ≥ 0` for every `x > 0`, the nonnegativity of the integral;
* the integral with base point `1` is larger at `3` than at `2`, and larger at `1/3` than at `1/2`;
* it is positive at `2`, and where it is below its values at `1/2` and `3/2`, `|x - 1| < 1/2`;
* `(x - 1) (1 - 1 / x) ≥ 0` for `x > 0`, at least a positive constant when `|x - 1| ≥ 1/2`;
* for `f(t) = 1 + e^{-t}` and `W = lyapunovIntegral id 1 ∘ f`, whose derivative is
  `-(f - 1) (1 - 1 / f)`, `tendsto_of_dissipation` gives `f → 1` and the convergence of `W`.
-/

namespace MathlibExtTest.Analysis.ODE.LyapunovIntegral

open Set MathlibExt.Analysis.ODE.LyapunovIntegral

private theorem id_continuousOn : ContinuousOn (id : ℝ → ℝ) (Ioi 0) := continuousOn_id

private theorem id_pos : ∀ x : ℝ, 0 < x → 0 < id x := fun _ hx => hx

private theorem id_strictMonoOn : StrictMonoOn (id : ℝ → ℝ) (Ioi 0) := strictMono_id.strictMonoOn _

example : lyapunovIntegral id 1 2 = 1 - Real.log 2 := by
  rw [lyapunovIntegral_id one_pos two_pos]
  norm_num

example {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  have h := lyapunovIntegral_nonneg id_continuousOn id_pos id_strictMonoOn one_pos hx
  rwa [lyapunovIntegral_id one_pos hx, div_one, one_mul] at h

example : lyapunovIntegral id 1 2 < lyapunovIntegral id 1 3 :=
  lyapunovIntegral_strictMonoOn id_continuousOn id_pos id_strictMonoOn one_pos
    (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by norm_num)) (by norm_num)

example : lyapunovIntegral id 1 (1 / 2) < lyapunovIntegral id 1 (1 / 3) :=
  lyapunovIntegral_strictAntiOn id_continuousOn id_pos id_strictMonoOn one_pos
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

example : 0 < lyapunovIntegral id 1 2 :=
  lyapunovIntegral_pos id_continuousOn id_pos id_strictMonoOn one_pos two_pos (by norm_num)

example {x : ℝ} (hx : 0 < x) (h₁ : lyapunovIntegral id 1 x < lyapunovIntegral id 1 (1 - 1 / 2))
    (h₂ : lyapunovIntegral id 1 x < lyapunovIntegral id 1 (1 + 1 / 2)) : |x - 1| < 1 / 2 :=
  abs_sub_lt_of_lyapunovIntegral_lt id_continuousOn id_pos id_strictMonoOn one_pos
    (by norm_num) (by norm_num) hx h₁ h₂

example {x : ℝ} (hx : 0 < x) : 0 ≤ (x - 1) * (1 - 1 / x) := by
  simpa using mul_one_sub_div_nonneg id_pos id_strictMonoOn one_pos hx

example : ∃ c > 0, ∀ x : ℝ, 0 < x → 1 / 2 ≤ |x - 1| → c ≤ (x - 1) * (1 - id 1 / id x) :=
  exists_le_mul_one_sub_div id_pos id_strictMonoOn one_pos (by norm_num)

private theorem hasDerivAt_one_add_exp_neg (t : ℝ) :
    HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-t)) t := by
  simpa using ((hasDerivAt_neg t).exp).const_add 1

example : Filter.Tendsto (fun t => 1 + Real.exp (-t)) Filter.atTop (nhds 1) ∧
    ∃ L, 0 ≤ L ∧ Filter.Tendsto (fun t => lyapunovIntegral id 1 (1 + Real.exp (-t)))
      Filter.atTop (nhds L) := by
  have hpos : ∀ t : ℝ, 0 < 1 + Real.exp (-t) := fun t => by positivity
  refine tendsto_of_dissipation id_pos id_strictMonoOn one_pos one_pos (M := 1)
    (W' := fun t => (1 - id 1 / id (1 + Real.exp (-t))) * -Real.exp (-t))
    (fun t _ => (hasDerivAt_one_add_exp_neg t).hasDerivWithinAt) (fun t _ => hpos t)
    (fun t ht => ?_) (fun t _ => ?_)
    (fun t _ => lyapunovIntegral_nonneg id_continuousOn id_pos id_strictMonoOn one_pos (hpos t))
    (fun t _ => le_of_eq ?_)
  · rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  · exact ((hasDerivAt_lyapunovIntegral id_continuousOn id_pos one_pos (hpos t)).comp t
      (hasDerivAt_one_add_exp_neg t)).hasDerivWithinAt
  · ring

end MathlibExtTest.Analysis.ODE.LyapunovIntegral
