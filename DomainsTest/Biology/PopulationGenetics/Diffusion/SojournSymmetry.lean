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
part, the general form, and checks that it is not a trivial identity: the fixation probabilities
of `+c` and `-c` differ, and the conditioned sojourn density is positive inside `(0, 1)`.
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

/-- Kimura's fixation probabilities from `x = 1/2` for `c = 1` and `c = -1`:
`(1 - e^{-2cx}) / (1 - e^{-2c})` is `1 / (1 + e^{-1})` against `1 / (1 + e)`. -/
theorem kimuraFixation_one_ne_neg_one : kimuraFixation 1 (1 / 2) ≠ kimuraFixation (-1) (1 / 2) := by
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

/-- The identity is not trivial, part one: the fixation probabilities of this diffusion from
`x = 1/2` differ for `c = 1` and `c = -1`. -/
example : fixationProb (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) (1 / 2) ≠
    fixationProb (dominanceDrift (-1) (1 / 2)) (fun x => x * (1 - x)) (1 / 2) := by
  have hb : ∀ c : ℝ, dominanceDrift c (1 / 2) = fun x => c * x * (1 - x) := fun c => by
    funext x
    simp only [dominanceDrift]
    ring
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [hb, hb, fixationProb_wrightFisher 1 hI, fixationProb_wrightFisher (-1) hI]
  exact kimuraFixation_one_ne_neg_one

/-- The identity is not trivial, part two: the sojourn density conditioned on fixation is
positive inside `(0, 1)`, here at `c = 1`, `p = 1/2` and `x = 1/3`, so the two sides of the
symmetry are not both `0`. -/
example :
    0 < conditionalGreen (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) (1 / 2) (1 / 3) := by
  have h := isRegularDiffusion_dominance 1 (1 / 2)
  have hS : ∀ q ∈ Ioc (0 : ℝ) 1,
      0 < scaleFunction (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) q := fun q hq => by
    have := h.strictMonoOn_scaleFunction (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
      ⟨hq.1.le, hq.2⟩ hq.1
    rwa [scaleFunction_zero] at this
  have hS13 := hS (1 / 3) ⟨by norm_num, by norm_num⟩
  have hS12 := hS (1 / 2) ⟨by norm_num, by norm_num⟩
  have hS1 := hS 1 ⟨by norm_num, le_rfl⟩
  have hgap : scaleFunction (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) (1 / 2) <
      scaleFunction (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) 1 :=
    h.strictMonoOn_scaleFunction ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hψ := scaleDensity_pos (dominanceDrift 1 (1 / 2)) (fun x => x * (1 - x)) (1 / 3)
  simp only [conditionalGreen, greenFunction, fixationProb]
  rw [min_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2),
    max_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)]
  have ha : (0 : ℝ) < 1 / 3 * (1 - 1 / 3) := by norm_num
  exact div_pos (mul_pos (div_pos (mul_pos (mul_pos two_pos hS13) (sub_pos.2 hgap))
    (mul_pos (mul_pos hS1 ha) hψ)) (div_pos hS13 hS1)) (div_pos hS12 hS1)

end DomainsTest.Biology.PopulationGenetics.Diffusion.SojournSymmetry
