/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.Overturning


/-!
# Nondimensional Stommel dynamics

## i. Overview

`EarthScience.stommel_nondimensional_reduced_dynamics` reduces the equal-volume salt
budgets with positive `V`, `k`, `alpha`, `beta`, `DeltaT0` and `d`, nonnegative `FS`,
the Stommel transport law and a nonnegative salinity contrast at the selected time.
Subtracting the budgets gives the contrast derivative; the closed-loop conservation
result gives zero total-salt derivative. Rescaling time and salinity gives the scalar
reduced equation and the positive, negative and zero transport regimes.

## ii. Key results

- `EarthScience.stommel_nondimensional_reduced_dynamics`: pointwise dimensional and
  nondimensional derivatives, scaling signs, total-salt conservation and transport regimes.

## iii. References

H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417.
-/

@[expose] public section

namespace EarthScience

/-- Nondimensional reduced dynamics of Stommel's equal-volume two-box model in the
fast-temperature-restoring limit, with fixed temperature contrast `DeltaT0 > 0`.
The closed-loop salt budgets include diffusive exchange at rate `d > 0` and
antisymmetric virtual salt forcing `±FS`, with `FS ≥ 0`. Their difference gives the
salinity-contrast equation. With `tau = d * t`, `y = beta * DeltaS / (alpha * DeltaT0)`,
`lambda = 2 * k * alpha * DeltaT0 / (V * d)` and
`mu = 2 * beta * FS / (V * d * alpha * DeltaT0)`, the reduced equation is
`dy/dtau = mu - y * (1 + lambda * |1 - y|)` on `y ≥ 0`.

This pointwise statement restricts to a nonnegative salinity contrast at the time under
consideration; it does not impose that restriction on other times. The normalized
transport is `qStar = q / (k * alpha * DeltaT0) = 1 - y`: `y < 1` is thermally driven
polar sinking, `y > 1` is salinity-driven reversed overturning, and `y = 1` is stagnation.
Total salt is conserved, consistently with `overturning_total_salt_deriv`, and the
transport regimes use the sign convention of `stommel_exchange_sign`.

Sources: H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417. -/
public theorem stommel_nondimensional_reduced_dynamics
    (V k alpha beta DeltaT0 d FS q t : ℝ) (S1 S2 : ℝ → ℝ)
    (hV : 0 < V) (hk : 0 < k) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (hDeltaT0 : 0 < DeltaT0) (hd : 0 < d) (hFS : 0 ≤ FS)
    (hq : q = k * (alpha * DeltaT0 - beta * (S1 t - S2 t)))
    (hDeltaS : 0 ≤ S1 t - S2 t)
    (h1 : HasDerivAt S1
      ((FS - |q| * (S1 t - S2 t) - V * d / 2 * (S1 t - S2 t)) / V) t)
    (h2 : HasDerivAt S2
      ((-FS + |q| * (S1 t - S2 t) + V * d / 2 * (S1 t - S2 t)) / V) t) :
    let DeltaS := fun s => S1 s - S2 s
    let y := fun tau => beta * DeltaS (tau / d) / (alpha * DeltaT0)
    let lambda := 2 * k * alpha * DeltaT0 / (V * d)
    let mu := 2 * beta * FS / (V * d * alpha * DeltaT0)
    let tau := d * t
    let g := fun z : ℝ => mu - z * (1 + lambda * |1 - z|)
    let qStar := q / (k * alpha * DeltaT0)
    HasDerivAt DeltaS ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) t ∧
    HasDerivAt (fun s => V * S1 s + V * S2 s) 0 t ∧
    0 < lambda ∧
    0 ≤ mu ∧
    y tau = beta * DeltaS t / (alpha * DeltaT0) ∧
    0 ≤ y tau ∧
    HasDerivAt y (g (y tau)) tau ∧
    qStar = 1 - y tau ∧
    (y tau < 1 ↔ 0 < qStar) ∧
    (1 < y tau ↔ qStar < 0) ∧
    (y tau = 1 ↔ qStar = 0)
    := by
  let DeltaS := fun s => S1 s - S2 s
  let y := fun tau => beta * DeltaS (tau / d) / (alpha * DeltaT0)
  let lambda := 2 * k * alpha * DeltaT0 / (V * d)
  let mu := 2 * beta * FS / (V * d * alpha * DeltaT0)
  let tau := d * t
  let g := fun z : ℝ => mu - z * (1 + lambda * |1 - z|)
  let qStar := q / (k * alpha * DeltaT0)
  change HasDerivAt DeltaS ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) t ∧
    HasDerivAt (fun s => V * S1 s + V * S2 s) 0 t ∧
    0 < lambda ∧ 0 ≤ mu ∧ y tau = beta * DeltaS t / (alpha * DeltaT0) ∧
    0 ≤ y tau ∧ HasDerivAt y (g (y tau)) tau ∧ qStar = 1 - y tau ∧
    (y tau < 1 ↔ 0 < qStar) ∧ (1 < y tau ↔ qStar < 0) ∧
    (y tau = 1 ↔ qStar = 0)
  have hA : 0 < alpha * DeltaT0 := mul_pos halpha hDeltaT0
  have hK : 0 < k * alpha * DeltaT0 := mul_pos (mul_pos hk halpha) hDeltaT0
  have hVd : 0 < V * d := mul_pos hV hd
  have htime : tau / d = t := mul_div_cancel_left₀ t hd.ne'
  have hy : y tau = beta * DeltaS t / (alpha * DeltaT0) := by
    dsimp only [y]
    rw [htime]
  have hcontrast : HasDerivAt DeltaS
      ((2 * FS - (2 * |q| + V * d) * DeltaS t) / V) t := by
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [DeltaS]
    field_simp
    ring
  have hsalt : HasDerivAt (fun s => V * S1 s + V * S2 s) 0 t := by
    refine (overturning_total_salt_deriv (q := q)
      (F1 := FS - V * d / 2 * DeltaS t)
      (F2 := -FS + V * d / 2 * DeltaS t) hV hV ?_ ?_).congr_deriv (by ring)
    · refine h1.congr_deriv ?_
      dsimp only [DeltaS]
      field_simp
      ring
    · refine h2.congr_deriv ?_
      dsimp only [DeltaS]
      field_simp
      ring
  have hlambda : 0 < lambda :=
    div_pos (mul_pos (mul_pos (mul_pos zero_lt_two hk) halpha) hDeltaT0) hVd
  have hmu : 0 ≤ mu := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hbeta.le) hFS)
    (mul_pos (mul_pos hVd halpha) hDeltaT0).le
  have hynonneg : 0 ≤ y tau := by
    rw [hy]
    exact div_nonneg (mul_nonneg hbeta.le hDeltaS) hA.le
  have htransport : q = (k * alpha * DeltaT0) * (1 - y tau) := by
    rw [hy, hq]
    field_simp
    ring
  have habs : |q| = (k * alpha * DeltaT0) * |1 - y tau| := by
    rw [htransport, abs_mul, abs_of_pos hK]
  have hqStar : qStar = 1 - y tau := by
    dsimp only [qStar]
    rw [htransport, mul_div_cancel_left₀ _ hK.ne']
  have hreduced : HasDerivAt y (g (y tau)) tau := by
    have hrescale := hcontrast.comp_of_eq tau ((hasDerivAt_id tau).div_const d) htime.symm
    refine ((hrescale.const_mul beta).div_const (alpha * DeltaT0)).congr_deriv ?_
    dsimp only [g, mu, lambda]
    rw [habs, hy]
    field_simp
    ring
  refine ⟨hcontrast, hsalt, hlambda, hmu, hy, hynonneg, hreduced, hqStar, ?_, ?_, ?_⟩
  · rw [hqStar]
    exact sub_pos.symm
  · rw [hqStar]
    exact sub_neg.symm
  · rw [hqStar]
    constructor <;> intro h <;> linarith

end EarthScience
