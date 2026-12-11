/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.BiofilmChemostatWashout
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open BiofilmChemostat MathlibExt.Analysis.ODE Set

-- Physical and rescaled time give different velocities below capacity.
example : physicalField 2 1 1 id id ![1, 1, 1] = ![-2, -1, 1] := by
  funext i; fin_cases i <;> norm_num [physicalField]

example : rescaledField 2 1 1 id id ![1, 1, 1] = ![-1, -(1 / 2), 1 / 2] := by
  funext i; fin_cases i <;> norm_num [rescaledField]

-- The entire face w=c is invariant, not stationary: nutrient and suspended biomass move.
example : rescaledField 2 1 1 id id ![0, 3, 2] = ![1, -3, 0] := by
  funext i; fin_cases i <;> norm_num [rescaledField]

namespace BiofilmChemostatTest

private noncomputable def low : Fin 3 → ℝ := ![0, 1/2, 1/2]
private noncomputable def high : Fin 3 → ℝ := ![1/100, 2, 2]

-- Coordinates: r = 1-w, U = u/r, H = (1-S)/r. These formulas also extend to r=0.
private noncomputable def coeff (z : Fin 3 → ℝ) : ℝ := 6 * z 1 - z 2 * (1 - z 0)

private noncomputable def lifted (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := z 0
  let U := z 1
  let H := z 2
  let S := 1 - r * H
  let k := coeff z
  ![-k * r ^ 2, 1 - r - U + (r * U) * (S - 6 + k),
    -H + S * (1 - r + r * U) + (r * H) * k]

private theorem kbounds {z : Fin 3 → ℝ} (hz : z ∈ Icc low high) :
    1 ≤ coeff z ∧ coeff z ≤ 12 := by
  have hr : 0 ≤ z 0 := hz.1 0
  have hr' : z 0 ≤ 1/100 := hz.2 0
  have hu : 1/2 ≤ z 1 := hz.1 1
  have hu' : z 1 ≤ 2 := hz.2 1
  have hh : 1/2 ≤ z 2 := hz.1 2
  have hh' : z 2 ≤ 2 := hz.2 2
  dsimp [coeff]
  constructor <;> nlinarith [mul_nonneg hr (show 0 ≤ z 2 by linarith),
    mul_nonneg (show 0 ≤ z 2 by linarith) (show 0 ≤ 1 - z 0 by linarith)]

private theorem lift_inward (z : Fin 3 → ℝ) (hz : z ∈ Icc low high) (i : Fin 3) :
    (z i = low i → 0 ≤ lifted z i) ∧ (z i = high i → lifted z i ≤ 0) := by
  have hr : 0 ≤ z 0 := hz.1 0
  have hr' : z 0 ≤ 1/100 := hz.2 0
  have hu : 1/2 ≤ z 1 := hz.1 1
  have hu' : z 1 ≤ 2 := hz.2 1
  have hh : 1/2 ≤ z 2 := hz.1 2
  have hh' : z 2 ≤ 2 := hz.2 2
  obtain ⟨hk, hk'⟩ := kbounds hz
  have hprod (v : ℝ) (h : 1/2 ≤ v) (h' : v ≤ 2) : 0 ≤ z 0 * v ∧ z 0 * v ≤ 1/50 := by
    refine ⟨mul_nonneg hr (by linarith), ?_⟩
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h')]
  obtain ⟨hp, hp'⟩ := hprod _ hu hu'
  obtain ⟨hj, hj'⟩ := hprod _ hh hh'
  let S := 1 - z 0 * z 2
  let b := 1 - z 0 + z 0 * z 1
  have hs : 49/50 ≤ S := by dsimp [S]; linarith
  have hs' : S ≤ 1 := by dsimp [S]; linarith
  have hb : 99/100 ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ 51/50 := by dsimp [b]; linarith
  have hsb : 9/10 ≤ S * b := by
    nlinarith only [mul_le_mul hs hb (by norm_num) (show 0 ≤ S by linarith)]
  have hsb' : S * b ≤ 51/50 := by
    nlinarith only [mul_le_mul hs' hb' (show 0 ≤ b by linarith) zero_le_one]
  have hterm : -(6/50) ≤ (z 0 * z 1) * (S - 6 + coeff z) := by
    nlinarith only [mul_nonneg hp (show 0 ≤ S + coeff z by linarith), hp']
  have hterm' : (z 0 * z 1) * (S - 6 + coeff z) ≤ 12/50 := by
    nlinarith only [mul_nonneg hp (show 0 ≤ 12 - (S - 6 + coeff z) by linarith), hp']
  have hwk := mul_le_mul hj' hk' (show 0 ≤ coeff z by linarith) (by norm_num : (0:ℝ) ≤ 1/50)
  fin_cases i
  · constructor
    · intro h; change z 0 = 0 at h; simp [lifted, h]
    · intro _; change -coeff z * z 0 ^ 2 ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · change (_ = 1/2 → 0 ≤ 1 - z 0 - z 1 + (z 0 * z 1) * (S - 6 + coeff z)) ∧
      (_ = 2 → 1 - z 0 - z 1 + (z 0 * z 1) * (S - 6 + coeff z) ≤ 0)
    constructor <;> intro h <;> linarith
  · change (_ = 1/2 → 0 ≤ -z 2 + S * b + (z 0 * z 2) * coeff z) ∧
      (_ = 2 → -z 2 + S * b + (z 0 * z 2) * coeff z ≤ 0)
    constructor <;> intro h <;> linarith [mul_nonneg hj (show 0 ≤ coeff z by linarith)]

private lemma inv_line (b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ ↦ (100 + b * t)⁻¹) (-b * ((100 + b * s)⁻¹) ^ 2) s := by
  have hp : 0 < 100 + b * s := by positivity
  convert (((hasDerivAt_id' s).const_mul b).const_add 100).inv hp.ne' using 1 <;> ring

/-- At capacity and sloughing rate one, attachment rate six and identity growth functions,
there is a rescaled trajectory from `(99/100,1/100,99/100)` with deficit `r=1-w` between
`1/(100+13τ)` and `1/(100+τ/2)` for every `τ ≥ 0`. Both `u` and `1-S` lie between `r/2`
and `2r`. In particular the state tends to `(1,0,1)` but the lower bound on its clock speed
has divergent integral. No assumption is made about any solution.

Sources: derived here from Duan and Pilyugin, arXiv:2411.05213v1, Eqs. (6)–(7), to test
the equality case excluded by the strict inequality in the proof of Lemma 4.2. -/
theorem critical_orbit_bounds : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![99/100, 1/100, 99/100] ∧
    ∀ t ≥ 0, HasDerivAt x (rescaledField 1 6 1 id id (x t)) t ∧
      (100 + 13*t)⁻¹ ≤ 1 - x t 2 ∧ 1 - x t 2 ≤ (100 + (1/2)*t)⁻¹ ∧
      (1 - x t 2)/2 ≤ x t 1 ∧ x t 1 ≤ 2*(1 - x t 2) ∧
      (1 - x t 2)/2 ≤ 1 - x t 0 ∧ 1 - x t 0 ≤ 2*(1 - x t 2) := by
  have hC : ContDiff ℝ 1 lifted := by
    apply contDiff_pi.2
    intro i
    fin_cases i <;> dsimp [lifted, coeff] <;> fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc low high)) hC.locallyLipschitz.locallyLipschitzOn
  have hlo : low ≤ high := by intro i; fin_cases i <;> norm_num [low, high]
  obtain ⟨z, z₀, box, dz⟩ := exists_forward_solution_in_Icc hlo hK lift_inward 0
    (x₀ := ![1/100, 1, 1]) (by constructor <;> intro i <;> fin_cases i <;> norm_num [low, high])
  let x (s : ℝ) : Fin 3 → ℝ := ![1-z s 0*z s 2, z s 0*z s 1, 1-z s 0]
  refine ⟨x, by dsimp [x]; rw [z₀]; norm_num, ?_⟩
  intro t ht
  have dx : HasDerivAt x (rescaledField 1 6 1 id id (x t)) t := by
    have d := hasDerivAt_pi.mp (dz t ht)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert ((d 0).mul (d 2)).const_sub 1 using 1 <;> dsimp [x, lifted, rescaledField, coeff] <;> ring
    · convert (d 0).mul (d 1) using 1 <;> dsimp [x, lifted, rescaledField, coeff] <;> ring
    · convert (d 0).const_sub 1 using 1 <;> dsimp [x, lifted, rescaledField, coeff] <;> ring
  have dr (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun τ ↦ z τ 0) (-coeff (z s) * z s 0 ^ 2) s :=
    hasDerivAt_pi.mp (dz s hs) 0
  have hrlo : (100 + 13*t)⁻¹ ≤ z t 0 := by
    refine ComparisonBounds.le_of_lt_on_eq (fun s hs ↦ inv_line 13 s (by norm_num) hs.1)
      (fun s hs ↦ dr s hs.1) (by rw [z₀]; norm_num) ?_ t ⟨ht, le_rfl⟩
    intro s hs he
    rw [← he]
    have hpos : 0 < ((100 + 13*s)⁻¹)^2 := by have := hs.1; positivity
    exact mul_lt_mul_of_pos_right (by linarith [(kbounds (box s hs.1)).2]) hpos
  have hrhi : z t 0 ≤ (100 + (1/2)*t)⁻¹ := by
    refine ComparisonBounds.le_of_lt_on_eq (fun s hs ↦ dr s hs.1)
      (fun s hs ↦ inv_line (1/2) s (by norm_num) hs.1) (by rw [z₀]; norm_num) ?_ t ⟨ht, le_rfl⟩
    intro s hs he
    rw [he]
    have hpos : 0 < ((100 + (1/2)*s)⁻¹)^2 := by have := hs.1; positivity
    exact mul_lt_mul_of_pos_right (by linarith [(kbounds (box s hs.1)).1]) hpos
  have h0 : 0 ≤ z t 0 := (box t ht).1 0
  have bb (v : ℝ) (hv : 1/2 ≤ v) (hv' : v ≤ 2) : z t 0/2 ≤ z t 0*v ∧ z t 0*v ≤ 2*z t 0 := by
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hv h0, mul_le_mul_of_nonneg_left hv' h0]
  obtain ⟨hu, hu'⟩ := bb _ ((box t ht).1 1) ((box t ht).2 1)
  obtain ⟨hh, hh'⟩ := bb _ ((box t ht).1 2) ((box t ht).2 2)
  refine ⟨dx, ?_⟩
  simpa [x] using hrlo.and (hrhi.and (hu.and (hu'.and (hh.and hh'))))

end BiofilmChemostatTest
