/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RedoxThreshold
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the redox threshold of the Great Oxidation Event

Concrete parameters with positive rates and no immigration (`u₁ = u₂ = 0`) test
threshold equality, oxygen balance, and both sides of the oxygen and density
thresholds. Explicit no-immigration solutions with positive densities test
log-ratio dynamics and both strict-monotonicity branches on the nonempty interval `[0, 1]`.

Source: A. H. Knoll and M. A. Nowak, "The timetable of evolution", Science Advances
3(5) (2017), e1603076, section "The GOE and its biological consequences" and Box 1
("A simple model for the GOE"), https://doi.org/10.1126/sciadv.1603076.
-/

namespace DomainsTest.Biology.RedoxThreshold

open WantedExt.Biology.RedoxThresholdWanted

private noncomputable def params : Params where
  r₁ := 2
  r₂ := 1
  c := 1
  u₁ := 0
  u₂ := 0
  a := 2
  b := 3
  α := 4
  r₁_pos := by norm_num
  r₂_pos := by norm_num
  c_pos := by norm_num
  u₁_nonneg := by norm_num
  u₂_nonneg := by norm_num
  a_pos := by norm_num
  b_pos := by norm_num
  α_pos := by norm_num

private noncomputable def density (k t : ℝ) : ℝ :=
  1 / (2 + k * Real.exp (-t / 2))

private noncomputable def availability (k t : ℝ) : ℝ :=
  (1 / 2 + density k t) / 2

private lemma denominator_pos (k : ℝ) (hk : -1 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    0 < 2 + k * Real.exp (-t / 2) := by
  have hpos := Real.exp_pos (-t / 2)
  have hle : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ k + 1) hpos.le]

private lemma density_pos (k : ℝ) (hk : -1 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    0 < density k t :=
  div_pos (by norm_num) (denominator_pos k hk t ht)

private lemma solution (k : ℝ) (hk : -1 ≤ k) :
    params.IsSolution (fun _ => 1 / 2) (density k) (availability k) := by
  intro t ht
  have hden := denominator_pos k hk t ht
  have he := ((hasDerivAt_id t).neg.div_const 2).exp
  have hd := (he.const_mul k).const_add 2
  have hx := (hasDerivAt_const t (1 : ℝ)).fun_div hd hden.ne'
  simp only [Pi.neg_apply, id_eq] at hx
  change HasDerivAt (density k) _ t at hx
  constructor
  · convert hasDerivAt_const t (1 / 2 : ℝ) using 1
    dsimp [params, availability]
    ring
  · convert hx using 1
    dsimp [params, density]
    generalize Real.exp (-t / 2) = q at hden ⊢
    field_simp [hden.ne']
    ring

example : params.r₁ * params.threshold = params.r₂ ∧
    params.a * (-2) - params.b * params.oxygen (-2) = 0 := by
  have h := params.redox_threshold (by norm_num [params])
  exact ⟨h.1, h.2.2.2.1 (-2)⟩

example : params.iron (1 / 2) < params.threshold ∧
    ¬params.iron (1 / 8) < params.threshold := by
  have h := (params.redox_threshold (by norm_num [params])).2.2.2.2.1
  constructor
  · exact (h (1 / 2) (by norm_num)).2 (by norm_num [params])
  · intro hlt
    have := (h (1 / 8) (by norm_num)).1 hlt
    norm_num [params] at this

example : params.iron (params.oxygen 1) < params.threshold ∧
    ¬params.iron (params.oxygen (1 / 4)) < params.threshold := by
  have h := (params.redox_threshold (by norm_num [params])).2.2.2.2.2
  constructor
  · exact (h 1 (by norm_num)).2 (by norm_num [params])
  · intro hlt
    have := (h (1 / 4) (by norm_num)).1 hlt
    norm_num [params] at this

example : HasDerivAt (fun t => Real.log ((1 / 2) / density 1 t))
    (-1 / 6) 0 := by
  have h := (params.redox_threshold (by norm_num [params])).2.1
    (fun _ => 1 / 2) (density 1) (availability 1) (solution 1 (by norm_num))
    rfl rfl 0 (by norm_num) (by norm_num) (density_pos 1 (by norm_num) 0 (by norm_num))
  convert h using 1
  norm_num [params, availability, density]

example : StrictMonoOn (fun t => (1 / 2) / density (-1) t) (Set.Icc 0 1) ∧
    (1 / 2) / density (-1) 0 < (1 / 2) / density (-1) 1 := by
  have h := (params.redox_threshold (by norm_num [params])).2.2.1
    (fun _ => 1 / 2) (density (-1)) (availability (-1)) 0 1
    (solution (-1) (by norm_num)) rfl rfl (by norm_num)
    (fun _ _ => by norm_num)
    (fun t ht => density_pos (-1) (by norm_num) t ht.1)
  have hm := h.1 (by
    intro t ht
    have hden := denominator_pos (-1) (by norm_num) t ht.1
    have he := Real.exp_pos (-t / 2)
    dsimp [params, Params.threshold, availability, density]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hx : (1 / 2 : ℝ) < 1 / (2 + -1 * Real.exp (-t / 2)) := by
      rw [lt_div_iff₀ hden]
      linarith
    linarith)
  exact ⟨hm, hm (by norm_num) (by norm_num) (by norm_num)⟩

example : StrictAntiOn (fun t => (1 / 2) / density 1 t) (Set.Icc 0 1) ∧
    (1 / 2) / density 1 1 < (1 / 2) / density 1 0 := by
  have h := (params.redox_threshold (by norm_num [params])).2.2.1
    (fun _ => 1 / 2) (density 1) (availability 1) 0 1
    (solution 1 (by norm_num)) rfl rfl (by norm_num)
    (fun _ _ => by norm_num)
    (fun t ht => density_pos 1 (by norm_num) t ht.1)
  have hm := h.2 (by
    intro t ht
    have hden := denominator_pos 1 (by norm_num) t ht.1
    have he := Real.exp_pos (-t / 2)
    dsimp [params, Params.threshold, availability, density]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hx : 1 / (2 + 1 * Real.exp (-t / 2)) < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hden]
      linarith
    linarith)
  exact ⟨hm, hm (by norm_num) (by norm_num) (by norm_num)⟩

end DomainsTest.Biology.RedoxThreshold
