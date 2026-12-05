/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LyapunovIntegral
import Mathlib.Tactic.NormNum

/-!
# Tests for Volterra-type Lyapunov integrals

For `φ = id`, which is continuous, positive and strictly increasing on `(0, ∞)`:

* `lyapunovIntegral id 1 2 = 1 - log 2`, from the closed form `x - a - a log (x / a)`;
* `x - 1 - log x ≥ 0` for every `x > 0`, the nonnegativity of the integral;
* the integral with base point `1` is larger at `3` than at `2`, and larger at `1/3` than at `1/2`.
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

end MathlibExtTest.Analysis.ODE.LyapunovIntegral
