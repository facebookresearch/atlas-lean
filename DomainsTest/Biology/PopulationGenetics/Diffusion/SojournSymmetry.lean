/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.SojournSymmetry
import Mathlib.Tactic.NormNum

/-!
# Tests for the conditional sojourn-time symmetry

The symmetry at the page's parameters (`N_e = 100`, `s = ±0.01`, `x = 1/4`), its mean-time
part, and a check that it is not a trivial identity: the fixation probabilities of `+c` and `-c`
differ, while the conditioned sojourn densities agree.
-/

@[expose] public section

set_option autoImplicit false

open Real Set

open MathlibExt.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion.SojournSymmetry

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.SojournSymmetry

/-- At `N_e = 100`, a single copy (`p = 1/200`), `s = ±1/100` and `x = 1/4`, the sojourn
densities conditioned on fixation agree. -/
example :
    conditionalGreen (dominanceDrift (100 * -(1 / 100)) (1 / 2)) (fun x => x * (1 - x))
        (1 / (2 * 100)) (1 / 4) =
      conditionalGreen (dominanceDrift (100 * (1 / 100)) (1 / 2)) (fun x => x * (1 - x))
        (1 / (2 * 100)) (1 / 4) :=
  (sojourn_symmetry_semidominant (by norm_num) (1 / 100)).1 (1 / 4) ⟨by norm_num, by norm_num⟩

/-- The mean times to fixation of `s = ±1/100` from a single copy at `N_e = 100` agree. -/
example :
    ∫ x in (0 : ℝ)..1, conditionalGreen (dominanceDrift (100 * -(1 / 100)) (1 / 2))
        (fun x => x * (1 - x)) (1 / (2 * 100)) x =
      ∫ x in (0 : ℝ)..1, conditionalGreen (dominanceDrift (100 * (1 / 100)) (1 / 2))
        (fun x => x * (1 - x)) (1 / (2 * 100)) x :=
  (sojourn_symmetry_semidominant (by norm_num) (1 / 100)).2

/-- The general form, from any starting frequency: `c = 1`, `p = 1/2`, `x = 1/3`. -/
example :
    conditionalGreen (dominanceDrift (-1) (1 / 2)) (fun x => x * (1 - x)) (1 / 2) (1 / 3) =
      conditionalGreen (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) (1 / 2) (1 / 3) :=
  conditionalGreen_dominanceDrift_half_neg 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- The identity is not trivial: the fixation probabilities from `x = 1/2` differ for `c = 1` and
`c = -1` (Kimura's `(1 - e^{-2cx}) / (1 - e^{-2c})`, `1 / (1 + e^{-1})` against `1 / (1 + e)`). -/
example : kimuraFixation 1 (1 / 2) ≠ kimuraFixation (-1) (1 / 2) := by
  have hlt : exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hgt : (1 : ℝ) < exp 1 := Real.one_lt_exp_iff.2 one_pos
  have h1 : kimuraFixation 1 (1 / 2) = 1 / (1 + exp (-1)) := by
    have hne : 1 - exp (-1 : ℝ) ≠ 0 := (sub_pos.2 hlt).ne'
    have hsq : exp (-2 * (1 : ℝ)) = exp (-1) * exp (-1) := by rw [← exp_add]; norm_num
    have hx : -2 * (1 : ℝ) * (1 / 2) = -1 := by norm_num
    simp only [kimuraFixation, one_ne_zero, ↓reduceIte, hsq, hx]
    rw [show (1 : ℝ) - exp (-1) * exp (-1) = (1 - exp (-1)) * (1 + exp (-1)) by ring,
      div_mul_eq_div_div, div_self hne]
  have h2 : kimuraFixation (-1) (1 / 2) = 1 / (1 + exp 1) := by
    have hne : 1 - exp (1 : ℝ) ≠ 0 := (sub_neg.2 hgt).ne
    have hsq : exp (-2 * (-1 : ℝ)) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have hx : -2 * (-1 : ℝ) * (1 / 2) = 1 := by norm_num
    have hc : (-1 : ℝ) ≠ 0 := by norm_num
    simp only [kimuraFixation, hc, ↓reduceIte, hsq, hx]
    rw [show (1 : ℝ) - exp 1 * exp 1 = (1 - exp 1) * (1 + exp 1) by ring,
      div_mul_eq_div_div, div_self hne]
  rw [h1, h2]
  intro h
  have hpos : 0 < 1 + exp (-1 : ℝ) := by positivity
  have hpos' : 0 < 1 + exp (1 : ℝ) := by positivity
  rw [div_eq_div_iff hpos.ne' hpos'.ne'] at h
  linarith

end DomainsTest.Biology.PopulationGenetics.Diffusion.SojournSymmetry
