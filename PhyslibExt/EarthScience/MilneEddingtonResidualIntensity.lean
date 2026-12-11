/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.EddingtonBarbier


/-!
# Residual intensity of a Milne–Eddington absorption line

## i. Overview

For a pure-absorption line in local thermodynamic equilibrium, the Planck function is
`B τc = a + b * τc` on nonnegative continuum optical depth, with `a > 0` and `b ≥ 0`.
For every nonnegative depth-independent opacity ratio and direction `0 < μ ≤ 1`, the line
and continuum intensities are differentiable on `Ici 0`, satisfy their transfer equations
using `derivWithin`, and decay after multiplication by `exp (-t / μ)` at infinity.
The emergent intensities, their quotient, angular integrability, fluxes, and residual-flux
bounds, equality cases, monotonicity, and positive strong-opacity limit follow.

## ii. Key results

- `PhyslibExt.Physics.milneEddington_residualIntensity`: the intensity and flux ratios,
  their bounds and equality cases, and the monotonicity and limit of the residual flux.

## iii. Table of contents

The private `affine_family_flux` applies
`PhyslibExt.Physics.eddington_barbier` to an affine source and transfers its angular
integrability and flux to an intensity family by equality on `Ioc 0 1`.

## iv. References

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf),
the Milne–Eddington equation and its pure-absorption case, and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the Eddington–Barbier relation and the Eddington–Milne model. Lecture 9 gives a moment
approximation; Lecture 10 gives the flux evaluation at optical depth two thirds. These sources do
not prove the combined exact intensity and flux ratios, angular integrability, monotonicity and
limit stated here.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PhyslibExt.Physics

private lemma affine_family_flux (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (J : ℝ → ℝ → ℝ)
    (hJ : ∀ μ ∈ Ioc (0 : ℝ) 1, DifferentiableOn ℝ (J μ) (Ici 0))
    (hODE : ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      μ * derivWithin (J μ) (Ici 0) t = J μ t - (a + c * t))
    (hInfinity : ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t => Real.exp (-t / μ) * J μ t) atTop (𝓝 0)) :
    (∀ μ ∈ Ioc (0 : ℝ) 1, J μ 0 = a + c * μ) ∧
    IntervalIntegrable (fun μ => J μ 0 * μ) volume 0 1 ∧
    2 * Real.pi * ∫ μ in (0 : ℝ)..1, J μ 0 * μ = Real.pi * (a + 2 * c / 3) := by
  have hS : ContinuousOn (fun t : ℝ => a + c * t) (Ici 0) := by fun_prop
  have hGrowth : ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), |a + c * t| ≤ C * (1 + t) := by
    refine ⟨a + c, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := ht
    rw [abs_of_nonneg (by positivity)]
    nlinarith [show 0 ≤ t from ht]
  have hEB := fun μ hμ => (PhyslibExt.Physics.eddington_barbier
    (fun t => a + c * t) (J μ) μ hμ hS hGrowth (hJ μ hμ)
    (hODE μ hμ) (hInfinity μ hμ)).2.2 a c (fun _ _ => rfl)
  have hem : ∀ μ ∈ Ioc (0 : ℝ) 1, J μ 0 = a + c * μ :=
    fun μ hμ => (hEB μ hμ).1.1
  have hOne := hEB 1 ⟨zero_lt_one, le_rfl⟩
  have hEq : EqOn
      (fun μ => (∫ t in Ici (0 : ℝ), (a + c * t) * Real.exp (-t / μ) / μ) * μ)
      (fun μ => J μ 0 * μ) (Ioc 0 1) := by
    intro μ hμ
    exact congrArg (fun x : ℝ => x * μ)
      ((hOne.2.1 μ hμ).1.trans (hem μ hμ).symm)
  have hint : IntervalIntegrable (fun μ => J μ 0 * μ) volume 0 1 := by
    apply IntervalIntegrable.congr _ hOne.2.2.1
    simpa only [uIoc_of_le zero_le_one] using hEq
  have hIntegral :
      (∫ μ in (0 : ℝ)..1, (∫ t in Ici (0 : ℝ),
        (a + c * t) * Real.exp (-t / μ) / μ) * μ) =
      ∫ μ in (0 : ℝ)..1, J μ 0 * μ := by
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall (fun μ hμ =>
      hEq (by simpa only [uIoc_of_le zero_le_one] using hμ))
  exact ⟨hem, hint, by rw [← hIntegral]; exact hOne.2.2.2.1.1⟩

/-- In the pure-absorption Milne–Eddington model in local thermodynamic equilibrium, let
`B τc = a + b * τc` for continuum optical depth `τc ≥ 0`, with `a > 0` and `b ≥ 0`.
For each depth-independent line-to-continuum opacity ratio `β ≥ 0`, line optical depth is
`t = (1 + β) * τc`, so its source is `B (t / (1 + β))`.
Let `Iν β μ t` and `Ic μ t` be line and continuum intensities in their respective optical
depths, differentiable on `[0, ∞)` for every `0 < μ ≤ 1`, satisfying `μ * I' = I - S` and
`exp (-t / μ) * I t → 0` as `t → ∞`. Derivatives are within `[0, ∞)`, including the right
derivative at the surface. Then the emergent intensities are `a + b * μ / (1 + β)` and
`a + b * μ`, and their quotient is `(a + b * μ / (1 + β)) / (a + b * μ)`.

With angular flux `2 * π * ∫ μ in 0..1, I μ 0 * μ`, both angular integrands are interval
integrable. The line and continuum fluxes are `π * (a + (2 / 3) * b / (1 + β))` and
`π * (a + (2 / 3) * b)`. Their quotient `R β` is
`(a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b)`, satisfies `0 < R β ≤ 1`, is
nonincreasing on `[0, ∞)`, and equals `1` if `β = 0` or `b = 0`. As `β → ∞`, it tends to
`a / (a + (2 / 3) * b) > 0`, so a strong absorption line retains a finite residual flux.

Sources: S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y
Astrofísica, Universidad Nacional Autónoma de México (2020),
[Lecture 9](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture09.pdf),
the Milne–Eddington equation and its pure-absorption case, and
[Lecture 10](https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture10.pdf),
the Eddington–Barbier relation and the Eddington–Milne model. Lecture 9 gives a moment
approximation; Lecture 10 gives the flux evaluation at optical depth two thirds. These sources do
not prove the combined exact intensity and flux ratios, angular integrability, monotonicity and
limit stated here. -/
public theorem milneEddington_residualIntensity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (B : ℝ → ℝ) (hB : ∀ τc ∈ Ici (0 : ℝ), B τc = a + b * τc)
    (Iν : ℝ → ℝ → ℝ → ℝ) (Ic : ℝ → ℝ → ℝ)
    (hIν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      DifferentiableOn ℝ (Iν β μ) (Ici 0))
    (hIc : ∀ μ ∈ Ioc (0 : ℝ) 1, DifferentiableOn ℝ (Ic μ) (Ici 0))
    (hODEν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      μ * derivWithin (Iν β μ) (Ici 0) t = Iν β μ t - B (t / (1 + β)))
    (hODEc : ∀ μ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      μ * derivWithin (Ic μ) (Ici 0) t = Ic μ t - B t)
    (hInfinityν : ∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t => Real.exp (-t / μ) * Iν β μ t) atTop (𝓝 0))
    (hInfinityc : ∀ μ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun t => Real.exp (-t / μ) * Ic μ t) atTop (𝓝 0)) :
    let r : ℝ → ℝ → ℝ := fun β μ => Iν β μ 0 / Ic μ 0
    let Fν : ℝ → ℝ := fun β => 2 * Real.pi * ∫ μ in (0 : ℝ)..1, Iν β μ 0 * μ
    let Fc : ℝ := 2 * Real.pi * ∫ μ in (0 : ℝ)..1, Ic μ 0 * μ
    let R : ℝ → ℝ := fun β => Fν β / Fc
    (∀ β ∈ Ici (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1,
      Iν β μ 0 = a + b * μ / (1 + β) ∧ Ic μ 0 = a + b * μ ∧
        r β μ = (a + b * μ / (1 + β)) / (a + b * μ)) ∧
    IntervalIntegrable (fun μ => Ic μ 0 * μ) volume 0 1 ∧
    Fc = Real.pi * (a + (2 / 3) * b) ∧
    (∀ β ∈ Ici (0 : ℝ),
      IntervalIntegrable (fun μ => Iν β μ 0 * μ) volume 0 1 ∧
      Fν β = Real.pi * (a + (2 / 3) * b / (1 + β)) ∧
      R β = (a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b) ∧
      0 < R β ∧ R β ≤ 1 ∧ (β = 0 ∨ b = 0 → R β = 1)) ∧
    AntitoneOn R (Ici 0) ∧
    Tendsto R atTop (𝓝 (a / (a + (2 / 3) * b))) ∧
    0 < a / (a + (2 / 3) * b)
    := by
  dsimp only
  have hc := affine_family_flux a b ha hb Ic hIc
    (fun μ hμ t ht => by simpa only [hB t ht] using hODEc μ hμ t ht) hInfinityc
  have hn : ∀ β ∈ Ici (0 : ℝ),
      (∀ μ ∈ Ioc (0 : ℝ) 1, Iν β μ 0 = a + b * μ / (1 + β)) ∧
      IntervalIntegrable (fun μ => Iν β μ 0 * μ) volume 0 1 ∧
      2 * Real.pi * ∫ μ in (0 : ℝ)..1, Iν β μ 0 * μ =
        Real.pi * (a + (2 / 3) * b / (1 + β)) := by
    intro β hβ
    have hd : 0 < 1 + β := by linarith [show 0 ≤ β from hβ]
    have hsource : ∀ t ∈ Ici (0 : ℝ),
        B (t / (1 + β)) = a + (b / (1 + β)) * t := by
      intro t ht
      rw [hB _ (div_nonneg ht hd.le)]
      ring
    have h := affine_family_flux a (b / (1 + β)) ha (div_nonneg hb hd.le)
      (Iν β) (hIν β hβ)
      (fun μ hμ t ht => by simpa only [hsource t ht] using hODEν β hβ μ hμ t ht)
      (hInfinityν β hβ)
    refine ⟨fun μ hμ => ?_, h.2.1, ?_⟩
    · simpa only [div_mul_eq_mul_div] using h.1 μ hμ
    · convert h.2.2 using 1; ring
  have hFc : 2 * Real.pi * ∫ μ in (0 : ℝ)..1, Ic μ 0 * μ =
      Real.pi * (a + (2 / 3) * b) := by
    convert hc.2.2 using 1; ring
  have hden : 0 < a + (2 / 3) * b := by positivity
  have hR : ∀ β ∈ Ici (0 : ℝ),
      (2 * Real.pi * ∫ μ in (0 : ℝ)..1, Iν β μ 0 * μ) /
        (2 * Real.pi * ∫ μ in (0 : ℝ)..1, Ic μ 0 * μ) =
      (a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b) := by
    intro β hβ
    rw [(hn β hβ).2.2, hFc]
    exact mul_div_mul_left _ _ (ne_of_gt Real.pi_pos)
  refine ⟨?_, hc.2.1, hFc, ?_, ?_, ?_, div_pos ha hden⟩
  · intro β hβ μ hμ
    exact ⟨(hn β hβ).1 μ hμ, hc.1 μ hμ,
      by rw [(hn β hβ).1 μ hμ, hc.1 μ hμ]⟩
  · intro β hβ
    have hd : 0 < 1 + β := by linarith [show 0 ≤ β from hβ]
    have hnum : 0 < a + (2 / 3) * b / (1 + β) := by positivity
    have hle : (2 / 3) * b / (1 + β) ≤ (2 / 3) * b := by
      exact (div_le_iff₀ hd).mpr (by nlinarith [show 0 ≤ β from hβ])
    refine ⟨(hn β hβ).2.1, (hn β hβ).2.2, hR β hβ, ?_, ?_, ?_⟩
    · rw [hR β hβ]
      exact div_pos hnum hden
    · rw [hR β hβ]
      exact (div_le_one hden).mpr (add_le_add (le_refl a) hle)
    · intro h
      rw [hR β hβ]
      rcases h with rfl | rfl
      · simp [ne_of_gt hden]
      · simp [ne_of_gt ha]
  · intro β hβ γ hγ hβγ
    dsimp only
    rw [hR β hβ, hR γ hγ]
    apply div_le_div_of_nonneg_right _ hden.le
    apply add_le_add (le_refl a)
    exact div_le_div_of_nonneg_left (by positivity)
      (by linarith [show 0 ≤ β from hβ]) (by linarith)
  · have ht : Tendsto (fun β : ℝ => 1 + β) atTop atTop := by
      exact tendsto_atTop_add_const_left atTop 1 tendsto_id
    have hz := ht.const_div_atTop ((2 / 3 : ℝ) * b)
    have hlim : Tendsto
        (fun β : ℝ => (a + (2 / 3) * b / (1 + β)) / (a + (2 / 3) * b))
        atTop (𝓝 (a / (a + (2 / 3) * b))) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hz).div_const (a + (2 / 3) * b)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    exact (hR β hβ).symm

end PhyslibExt.Physics
