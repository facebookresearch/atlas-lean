/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten
import Mathlib.Analysis.Calculus.Deriv.Inv
import PhyslibExt.Chemistry.Kinetics.RateLaws

/-!
# Ho–McKay pseudo-second-order sorption kinetics

In a batch experiment, `q_e > 0` is the equilibrium uptake, `k₂ > 0` is the rate constant,
and time starts at `t = 0`. The uptake starts at zero and obeys `q' = k₂ (q_e - q)²`.
The remaining capacity `q_e - q` follows the `2A → P` decay law with rate constant `k₂ / 2`;
its positive-solution uniqueness theorem identifies every sub-equilibrium solution on `[0, ∞)`.
Only the right derivative of the trajectory is needed at time zero.

The closed form is a total real function, set to zero by real division at a zero denominator.
It solves the ODE away from that pole. In the physical regime it increases strictly from zero
toward `q_e`, reaching half of `q_e` at `1 / (k₂ q_e)`, with initial rate `k₂ q_e²`.
For `t > 0` the linear plot of `t / q` against `t` has slope `1 / q_e` and intercept
`1 / (k₂ q_e²)`. The two coefficients recover both parameters. A fit alone does not identify
an adsorption mechanism.

## Reference

S. Gazvineh, M. Adeli and M. Nemati, “Metal-organic frameworks with linear and branched polyol
backbones for dye removal”, *Scientific Reports* (2026), Eq. (4),
<https://doi.org/10.1038/s41598-026-37325-0>.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.PseudoSecondOrderSorption

open Filter Topology Set
open MathlibExt.Biology.Dynamics.MichaelisMenten
open _root_.Chemistry.Kinetics (secondOrderAASol_unique)

/-- The Ho–McKay uptake `k₂ q_e² t / (1 + k₂ q_e t)` for all real inputs, with value zero
when the denominator vanishes. The batch sorption model uses `q_e > 0`, `k₂ > 0`, `t ≥ 0`,
where this denominator is positive. -/
noncomputable def psoUptake (q_e k₂ t : ℝ) : ℝ :=
  k₂ * q_e ^ 2 * t / (1 + k₂ * q_e * t)

/-- For any real equilibrium uptake and rate constant, the uptake at time zero is zero. -/
@[simp] theorem psoUptake_zero (q_e k₂ : ℝ) : psoUptake q_e k₂ 0 = 0 := by
  simp [psoUptake]

/-- At any real time with `1 + k₂ q_e t ≠ 0`, the total uptake law has derivative
`k₂ (q_e - q(t))²`. In particular this holds throughout the physical regime. -/
theorem hasDerivAt_psoUptake {q_e k₂ t : ℝ} (hd : 1 + k₂ * q_e * t ≠ 0) :
    HasDerivAt (psoUptake q_e k₂) (k₂ * (q_e - psoUptake q_e k₂ t) ^ 2) t := by
  have hn := (hasDerivAt_id' t).const_mul (k₂ * q_e ^ 2)
  have hden := ((hasDerivAt_id' t).const_mul (k₂ * q_e)).const_add 1
  apply (hn.fun_div hden hd).congr_deriv
  unfold psoUptake
  field_simp
  ring

/-- At time zero the derivative of the uptake is `k₂ q_e²` for all real `q_e` and `k₂`. -/
theorem hasDerivAt_psoUptake_zero (q_e k₂ : ℝ) :
    HasDerivAt (psoUptake q_e k₂) (k₂ * q_e ^ 2) 0 := by
  simpa using hasDerivAt_psoUptake (q_e := q_e) (k₂ := k₂) (t := 0) (by simp)

/-- Extend a trajectory to negative time by its tangent line at zero. The extension lets
half-line data enter an ODE uniqueness theorem stated using two-sided derivatives. -/
private theorem exists_extension_Ici {f v : ℝ → ℝ}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (v t) (Ici 0) t) :
    ∃ g : ℝ → ℝ, EqOn g f (Ici 0) ∧ ∀ t ≥ 0, HasDerivAt g (v t) t := by
  let g (t : ℝ) := if 0 ≤ t then f t else f 0 + v 0 * t
  have hr : EqOn g f (Ici 0) := fun _ ht ↦ ite_eq_left ht
  refine ⟨g, hr, fun t ht ↦ ?_⟩
  have hd := (hf t ht).congr_of_mem hr ht
  rcases ht.eq_or_lt with rfl | ht'
  · have hl : EqOn g (fun x ↦ f 0 + v 0 * x) (Iic 0) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx
      · simp [g]
      · exact ite_eq_right hx.not_ge
    have ha := ((hasDerivAt_id' (0 : ℝ)).const_mul (v 0)).const_add (f 0)
    have hl' : HasDerivWithinAt g (v 0) (Iic 0) 0 := by
      simpa only [mul_one] using ha.hasDerivWithinAt.congr_of_mem hl (show (0 : ℝ) ≤ 0 from le_rfl)
    simpa only [Ici_union_Iic, hasDerivWithinAt_univ] using hd.union hl'
  · exact hd.hasDerivAt (Ici_mem_nhds ht')

/-- For positive `q_e` and `k₂`, a trajectory starting at zero, staying below `q_e`, and solving
the ODE within `[0, ∞)` equals the uptake law there. At zero only the right derivative is required;
no hypothesis concerns the trajectory at negative times. -/
theorem psoUptake_unique {q_e k₂ : ℝ} (he : 0 < q_e) (hk : 0 < k₂) {q : ℝ → ℝ}
    (h₀ : q 0 = 0) (hsub : ∀ t ≥ 0, q t < q_e)
    (hode : ∀ t ≥ 0, HasDerivWithinAt q (k₂ * (q_e - q t) ^ 2) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) : q t = psoUptake q_e k₂ t := by
  have htwo : 2 * (k₂ / 2) = k₂ := by ring
  obtain ⟨g, hg, hd⟩ := exists_extension_Ici hode
  have hgap := secondOrderAASol_unique q_e (k₂ / 2) (fun x ↦ q_e - g x) (by positivity) he
    (fun x hx ↦ by simpa only [hg hx, htwo, neg_mul] using (hd x hx).const_sub q_e)
    (fun x hx ↦ by simpa only [hg hx] using sub_pos.mpr (hsub x hx))
    (by simp [hg (show (0 : ℝ) ∈ Ici 0 from le_rfl), h₀]) t ht
  change q_e - g t = q_e / (1 + 2 * (k₂ / 2) * q_e * t) at hgap
  rw [hg ht, htwo, eq_div_iff (by positivity)] at hgap
  rw [psoUptake, eq_div_iff (by positivity)]
  linear_combination -hgap

/-- If `k₂ q_e ≠ 0`, uptake as a function of real time is the Michaelis–Menten saturation
curve with maximum parameter `q_e` and half-saturation parameter `1 / (k₂ q_e)`. This is a
rational identity, not an identification of the two physical mechanisms. -/
theorem psoUptake_eq_mmRate {q_e k₂ : ℝ} (hc : k₂ * q_e ≠ 0) :
    psoUptake q_e k₂ = mmRate q_e (1 / (k₂ * q_e)) := by
  funext t
  unfold psoUptake mmRate
  rw [div_add' 1 t _ hc, div_div_eq_mul_div]
  congr 1 <;> ring

/-- For positive `q_e` and `k₂`, uptake at every nonnegative time lies in `[0, q_e)`. -/
theorem psoUptake_bounds {q_e k₂ t : ℝ} (he : 0 < q_e) (hk : 0 < k₂) (ht : 0 ≤ t) :
    0 ≤ psoUptake q_e k₂ t ∧ psoUptake q_e k₂ t < q_e := by
  rw [psoUptake_eq_mmRate (mul_pos hk he).ne']
  exact ⟨(mmRate_nonneg_and_le he.le (by positivity) ht).1, mmRate_lt he (by positivity) ht⟩

/-- For positive equilibrium uptake and rate constant, uptake is strictly increasing on `[0, ∞)`. -/
theorem psoUptake_strictMonoOn {q_e k₂ : ℝ} (he : 0 < q_e) (hk : 0 < k₂) :
    StrictMonoOn (psoUptake q_e k₂) (Ici 0) := by
  rw [psoUptake_eq_mmRate (mul_pos hk he).ne']
  exact mmRate_strictMono he (by positivity)

/-- For positive equilibrium uptake and rate constant, uptake tends to `q_e` as `t → ∞`. -/
theorem tendsto_psoUptake {q_e k₂ : ℝ} (he : 0 < q_e) (hk : 0 < k₂) :
    Tendsto (psoUptake q_e k₂) atTop (𝓝 q_e) := by
  rw [psoUptake_eq_mmRate (mul_pos hk he).ne']
  exact tendsto_mmRate _ _

/-- For positive `q_e` and `k₂`, the uptake at time `1 / (k₂ q_e)` is exactly `q_e / 2`. -/
theorem psoUptake_halfTime {q_e k₂ : ℝ} (he : 0 < q_e) (hk : 0 < k₂) :
    psoUptake q_e k₂ (1 / (k₂ * q_e)) = q_e / 2 := by
  rw [psoUptake_eq_mmRate (mul_pos hk he).ne']
  exact mmRate_michaelisConstant (by positivity)

/-- For positive `q_e`, `k₂`, and `t`, a real observation `q` equals the uptake exactly when
it is nonzero and lies on the Ho–McKay line `t/q = 1/(k₂ q_e²) + t/q_e`. -/
theorem psoUptake_eq_iff_linearPlot {q_e k₂ t q : ℝ} (he : 0 < q_e) (hk : 0 < k₂)
    (ht : 0 < t) : q = psoUptake q_e k₂ t ↔ q ≠ 0 ∧ t / q = 1 / (k₂ * q_e ^ 2) + t / q_e := by
  have hu : 0 < psoUptake q_e k₂ t := by unfold psoUptake; positivity
  have hplot : t / psoUptake q_e k₂ t = 1 / (k₂ * q_e ^ 2) + t / q_e := by
    unfold psoUptake
    rw [div_div_eq_mul_div]
    field_simp
  rw [← hplot]
  constructor
  · rintro rfl
    exact ⟨hu.ne', rfl⟩
  · rintro ⟨hq, h⟩
    exact (mul_left_cancel₀ ht.ne' ((div_eq_div_iff hq hu.ne').mp h)).symm

/-- Positive fitted slope `s` and intercept `i` are the Ho–McKay coefficients of `q_e, k₂`
if and only if `q_e = 1/s` and `k₂ = s²/i`. Thus a positive fit determines both parameters. -/
theorem pso_parameters_iff {s i q_e k₂ : ℝ} (hs : 0 < s) (hi : 0 < i) :
    (s = 1 / q_e ∧ i = 1 / (k₂ * q_e ^ 2)) ↔ (q_e = 1 / s ∧ k₂ = s ^ 2 / i) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have he : q_e ≠ 0 := by intro h; simp [h] at hs
    refine ⟨by simp, ?_⟩
    rw [div_div_eq_mul_div]
    field_simp
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    field_simp

end Domains.Chemistry.Kinetics.PseudoSecondOrderSorption
