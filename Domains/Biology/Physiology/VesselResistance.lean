/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vessel resistance under Poiseuille's law

A blood vessel is modelled as a uniform horizontal circular tube `t : Tube` of length `L > 0` and
radius `r > 0` carrying a fluid of viscosity `μ > 0` in laminar Poiseuille flow
(`FluidDynamics.Hydraulics.PoiseuilleSeries.Tube`). Its inlet-minus-outlet pressure drop at the
signed volumetric flow `Q` is `Tube.drop t Q`, and Poiseuille's law `Δp = 8 μ L Q / (π r⁴)`
relating the two is the one-tube case of
`FluidDynamics.Hydraulics.PoiseuilleSeries.poiseuille_series_pump_power`. So the resistance
`R = Δp / Q`, for `Q ≠ 0`, is `Tube.resistance t = 8 μ L / (π r⁴)`. With `μ` and `L` fixed it
scales as the inverse fourth power of the radius, and at a fixed pressure drop the flow scales as
its fourth power.

## Main results

* `poiseuille_resistance_scaling`: the resistance as the ratio of pressure drop to flow, its
  scaling with the radius, the flow at a fixed pressure drop, and the cases of halving and
  doubling the radius.

## References

* J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax (2022), Section 20.2,
  "Variables Affecting Blood Flow and Blood Pressure".
-/

namespace Domains.Biology.Physiology.VesselResistance

open FluidDynamics.Hydraulics.PoiseuilleSeries

-- Poiseuille's law for one tube: the series law for the chain made of that tube alone.
private lemma drop_eq_mul_resistance (t : Tube) (Q : ℝ) : t.drop Q = Q * t.resistance := by
  simpa [seriesDrop, junctionPressure, Fin.partialSum] using
    (poiseuille_series_pump_power ![t] 0 Q).1

-- The same viscosity and length with the radius scaled by `k` divide the resistance by `k⁴`.
private lemma resistance_mul_pow (t t' : Tube) {k : ℝ} (hk : 0 < k)
    (hμ : t'.viscosity = t.viscosity) (hL : t'.length = t.length)
    (hr : t'.radius = k * t.radius) : t'.resistance * k ^ 4 = t.resistance := by
  simp only [Tube.resistance, hμ, hL, hr]
  field_simp [Real.pi_ne_zero, hk.ne', t.radius_pos.ne']

/-- **Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius.**
Model a blood vessel as a uniform horizontal circular tube `t : Tube` of length `L > 0` and
radius `r > 0` carrying a fluid of viscosity `μ > 0` in laminar Poiseuille flow. Its
inlet-minus-outlet pressure drop at the signed volumetric flow `Q` is `Δp = Tube.drop t Q`, which
Poiseuille's law relates to `Q` (`poiseuille_series_pump_power`, for the chain made of `t` alone).
Then:

1. for every `Q ≠ 0` the resistance `R(r) = Δp / Q` is `Tube.resistance t`, which is
   `8 μ L / (π r⁴)`;
2. for every `k > 0` and every tube `t'` with the same viscosity and length and radius `k r`,
   `R(k r) = k⁻⁴ R(r)`, and at a fixed pressure drop the flow scales as `Q(k r) = k⁴ Q(r)`:
   a flow `Q'` through `t'` gives the same pressure drop as a flow `Q` through `t` if and only if
   `Q' = k⁴ Q`;
3. halving the radius multiplies the resistance by `16`: `R(r / 2) = 16 R(r)`;
4. doubling the radius divides the resistance by `16`: `R(2 r) = R(r) / 16`.

Here `R(r')` is `Tube.resistance` of a tube with the viscosity and length of `t` and radius `r'`,
and `k⁻⁴` is the integer power `k ^ (-4 : ℤ)`.

Source: J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax (2022), Section 20.2,
"Variables Affecting Blood Flow and Blood Pressure": Poiseuille's equation, the resistance
`8 η λ / (π r⁴)`, and a vessel constricted to half its radius (16 times the resistance) or dilated
to twice its radius (1/16 of the resistance). -/
public theorem poiseuille_resistance_scaling (t : Tube) :
    ((∀ Q : ℝ, Q ≠ 0 → t.drop Q / Q = t.resistance) ∧
      t.resistance = 8 * t.viscosity * t.length / (Real.pi * t.radius ^ 4)) ∧
    (∀ k : ℝ, 0 < k → ∀ t' : Tube, t'.viscosity = t.viscosity → t'.length = t.length →
      t'.radius = k * t.radius →
      t'.resistance = k ^ (-4 : ℤ) * t.resistance ∧
        ∀ Q Q' : ℝ, t'.drop Q' = t.drop Q ↔ Q' = k ^ 4 * Q) ∧
    (∀ t' : Tube, t'.viscosity = t.viscosity → t'.length = t.length →
      t'.radius = t.radius / 2 → t'.resistance = 16 * t.resistance) ∧
    (∀ t' : Tube, t'.viscosity = t.viscosity → t'.length = t.length →
      t'.radius = 2 * t.radius → t'.resistance = t.resistance / 16) := by
  have scale : ∀ k : ℝ, 0 < k → ∀ t' : Tube, t'.viscosity = t.viscosity →
      t'.length = t.length → t'.radius = k * t.radius →
      t'.resistance = k ^ (-4 : ℤ) * t.resistance := by
    intro k hk t' hμ hL hr
    rw [← resistance_mul_pow t t' hk hμ hL hr, zpow_neg, zpow_ofNat]
    field_simp [(pow_pos hk 4).ne']
  refine ⟨⟨fun Q hQ => ?_, rfl⟩, fun k hk t' hμ hL hr => ⟨scale k hk t' hμ hL hr, fun Q Q' => ?_⟩,
    fun t' hμ hL hr => ?_, fun t' hμ hL hr => ?_⟩
  · rw [drop_eq_mul_resistance, mul_div_cancel_left₀ _ hQ]
  · rw [drop_eq_mul_resistance, drop_eq_mul_resistance, ← resistance_mul_pow t t' hk hμ hL hr,
      show Q * (t'.resistance * k ^ 4) = k ^ 4 * Q * t'.resistance by ring,
      mul_left_inj' t'.resistance_pos.ne']
  · rw [scale (1 / 2) (by norm_num) t' hμ hL (by rw [hr]; ring)]
    norm_num
  · rw [scale 2 (by norm_num) t' hμ hL hr]
    norm_num
    ring

end Domains.Biology.Physiology.VesselResistance
