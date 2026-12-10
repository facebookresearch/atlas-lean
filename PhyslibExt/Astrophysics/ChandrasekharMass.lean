/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The mass of an index-three Lane–Emden star

Enclosed mass, the index-three length scale and the Chandrasekhar mass formula for a
regular index-three Lane–Emden profile.

## i. Overview

A spherical star of density `ρ` contains the mass `m(r) = ∫₀ʳ 4π s² ρ(s) ds` inside the
radius `r`. For an index-three polytrope `P = K ρ^(4/3)` with central density `ρc` the
density is `ρ(r) = ρc θ(r/a)³`, where `θ` is a normalized Lane–Emden profile with first
zero `z` and `a = √(K/(π G)) ρc^(-1/3)` is the length scale; the radius is `R = a z`.
Changing variables, the mass inside `a b` is `4π a³ ρc ∫₀ᵇ x² θ(x)³ dx`, and
`a³ ρc = (K/(π G))^(3/2)` does not depend on `ρc`. For the ideal, cold, ultra-relativistic
electron gas `K = (3π²)^(1/3) ℏc / (4 m^(4/3))`, with `m = μₑ mᵤ` the mass per electron, so
the mass of the whole star is `M = (√(3π)/2) ω (ℏc/G)^(3/2) / m²` with `ω = -z² θ'(z)`.

The results here are conditional on a regular profile. Existence and uniqueness of the
profile, and the converse that every hydrostatic star is such a profile, are proved in the
other `ChandrasekharMass` files. Nothing here concerns the full (not purely
ultra-relativistic) equation of state.

## ii. Key results

- `PhyslibExt.Astrophysics.WhiteDwarf.mass` : the mass enclosed by a density.
- `PhyslibExt.Astrophysics.WhiteDwarf.enclosedMass` : the mass of a rescaled profile, with
  the bridge `PhyslibExt.Astrophysics.WhiteDwarf.enclosedMass_eq_mass`.
- `PhyslibExt.Astrophysics.WhiteDwarf.IsRegularProfile` : a regular index-three profile.
- `PhyslibExt.Astrophysics.WhiteDwarf.lengthScale` : the index-three length scale.
- `PhyslibExt.Astrophysics.WhiteDwarf.radius_tendsto_zero` : `R = a z → 0` as `ρc → ∞`.
- `PhyslibExt.Astrophysics.WhiteDwarf.chandrasekharMass_of_regularProfile` : the
  Chandrasekhar mass formula.

## iii. Table of contents

- A. Enclosed mass
- B. Regular index-three profiles
- C. The index-three length scale
- D. The ultra-relativistic electron gas and the mass formula

## iv. References

- O. R. Pols, *Stellar Structure and Evolution* (2011), §4.1 and equations (3.37), (4.21).
- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, Astrophys. J. 74 (1931) 81,
  <https://doi.org/10.1086/143324>.
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure* (1939), Chapter IV.
-/

open Set MeasureTheory Real Filter
open scoped Topology

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-! ## A. Enclosed mass -/

/-- Mass enclosed in the radius `r` by a spherically symmetric density `ρ`:
`m(r) = ∫₀ʳ 4π s² ρ(s) ds`. Physically `0 ≤ r` and `ρ` is integrable on `[0, r]`. Outside
that domain the value is Mathlib's interval integral (oriented for `r < 0`, and `0` when
`s ↦ 4π s² ρ(s)` is not interval-integrable between `0` and `r`) and has no physical
meaning. -/
@[expose] public noncomputable def mass (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * ρ s

/-- No mass is enclosed in radius zero. -/
@[simp] public lemma mass_zero (ρ : ℝ → ℝ) : mass ρ 0 = 0 := by
  simp [mass]

/-- The mass is `4π` times the second moment: `m(r) = 4π ∫₀ʳ t² ρ(t) dt`. -/
public lemma mass_eq {ρ : ℝ → ℝ} (r : ℝ) :
    mass ρ r = 4 * π * ∫ t in (0 : ℝ)..r, t ^ 2 * ρ t := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring

/-- Mass inside the dimensionless radius `b` of the density `r ↦ ρc θ(r/a)³` obtained from
a profile `θ`, a length scale `a` and a central density `ρc`: by definition the physical
`mass` of that density at the radius `a b` (see `enclosedMass_eq_mass`). -/
@[expose] public noncomputable def enclosedMass (θ : ℝ → ℝ) (a ρc b : ℝ) : ℝ :=
  mass (fun r => ρc * θ (r / a) ^ 3) (a * b)

/-- Bridge to the physical mass: `enclosedMass θ a ρc b` is the `mass` of the rescaled
density `ρc θ(r/a)³` at the radius `a b`. This holds by definition. -/
public lemma enclosedMass_eq_mass (θ : ℝ → ℝ) (a ρc b : ℝ) :
    enclosedMass θ a ρc b = mass (fun r => ρc * θ (r / a) ^ 3) (a * b) := rfl

/-- A density that equals the rescaled profile `ρc θ(s/a)³` on `[0, r]`, with `a ≠ 0` and
`0 ≤ r`, encloses the mass `enclosedMass θ a ρc (r / a)` in the radius `r`. -/
public lemma mass_eq_enclosedMass {ρ θ : ℝ → ℝ} {a ρc r : ℝ} (ha : a ≠ 0) (hr : 0 ≤ r)
    (h : EqOn ρ (fun s => ρc * θ (s / a) ^ 3) (Icc 0 r)) :
    mass ρ r = enclosedMass θ a ρc (r / a) := by
  have hcancel : a * (r / a) = r := by field_simp
  rw [enclosedMass_eq_mass, hcancel]
  unfold mass
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr] at hs
  simp only [h hs]

/-- Changing variables to the dimensionless radius separates the scale `a ^ 3 * ρc`
from the shape of the density profile. -/
public lemma enclosedMass_eq_dimensionless (θ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (ρc b : ℝ) :
    enclosedMass θ a ρc b = 4 * π * a ^ 3 * ρc * (∫ x in (0 : ℝ)..b, x ^ 2 * θ x ^ 3) := by
  let f : ℝ → ℝ := fun x => x ^ 2 * θ x ^ 3
  rw [enclosedMass_eq_mass]
  unfold mass
  beta_reduce
  calc
    _ = ∫ r in (0 : ℝ)..a * b, (4 * π * a ^ 2 * ρc) * f (r / a) := by
      apply intervalIntegral.integral_congr
      intro r _
      dsimp [f]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f ha.ne']
      simp only [zero_div, mul_div_cancel_left₀ _ ha.ne', smul_eq_mul]
      dsimp [f]
      ring

/-! ## B. Regular index-three profiles -/

/-- A regular normalized index-three Lane–Emden profile `θ` on `[0, z]`, where `z` is the
first zero. In full:
- `0 < z`, and `θ` is differentiable on the closed interval `[0, z]` (one-sided at the
  ends);
- `θ(0) = 1`, `θ > 0` on `[0, z)` and `θ(z) = 0`;
- the slope `θ'`, taken as the derivative within `[0, z]`, vanishes at the center;
- the flux `-x² θ'(x)` is continuous on `[0, z]`; at the surface `θ'(z)` is the derivative
  from inside the star (regular surface flux);
- on `(0, z)` the flux has derivative `x² θ(x)³`, i.e. `(x² θ')' = -x² θ³`, the
  index-three Lane–Emden equation.
The mass is never defined as a boundary derivative: `IsRegularProfile.massIntegral` proves
that the integrated density is the flux. -/
public structure IsRegularProfile (θ : ℝ → ℝ) (z : ℝ) : Prop where
  /-- The first zero lies at a positive radius. -/
  radius_pos : 0 < z
  /-- `θ` is differentiable on the closed interval `[0, z]`. -/
  differentiableOn : DifferentiableOn ℝ θ (Icc 0 z)
  /-- Normalization at the center. -/
  center : θ 0 = 1
  /-- `θ` is positive inside the star. -/
  positive : ∀ x ∈ Ico 0 z, 0 < θ x
  /-- `θ` vanishes at the surface `z`. -/
  surface : θ z = 0
  /-- Regular center: the slope vanishes. -/
  slope_center : derivWithin θ (Icc 0 z) 0 = 0
  /-- The flux `-x² θ'(x)` is continuous on `[0, z]`, center and surface included. -/
  flux_continuousOn : ContinuousOn (fun x => -(x ^ 2 * derivWithin θ (Icc 0 z) x)) (Icc 0 z)
  /-- The index-three Lane–Emden equation in flux form on `(0, z)`. -/
  equation : ∀ x ∈ Ioo 0 z, HasDerivAt (fun s => -(s ^ 2 * derivWithin θ (Icc 0 z) s))
    (x ^ 2 * θ x ^ 3) x

/-- The integrated density up to any interior radius (or the surface) is the outward
Lane–Emden flux there. Integrating the ODE proves this identity; the mass has not been
defined as a derivative at the boundary. -/
public lemma IsRegularProfile.massIntegral {θ : ℝ → ℝ} {z : ℝ} (h : IsRegularProfile θ z)
    {b : ℝ} (hb : b ∈ Icc 0 z) :
    (∫ x in (0 : ℝ)..b, x ^ 2 * θ x ^ 3) = -(b ^ 2 * derivWithin θ (Icc 0 z) b) := by
  have hs : Icc 0 b ⊆ Icc 0 z := Icc_subset_Icc le_rfl hb.2
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb.1
    ((continuous_id.continuousOn.pow 2).mul ((h.differentiableOn.continuousOn.mono hs).pow 3))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (h.flux_continuousOn.mono hs) (fun x hx => h.equation x ⟨hx.1, hx.2.trans_le hb.2⟩) hi

/-- For a regular profile `θ` with first zero `z`, a length scale `a > 0`, a central density
`ρc > 0` and `b ∈ [0, z)`, the mass enclosed at `b` is strictly less than at `z`. Positivity
of the missing shell, rather than an imposed surface-mass ordering, gives the inequality. -/
public lemma IsRegularProfile.enclosedMass_lt_surface {θ : ℝ → ℝ} {z a ρc b : ℝ}
    (h : IsRegularProfile θ z) (ha : 0 < a) (hρ : 0 < ρc) (hb : b ∈ Ico 0 z) :
    enclosedMass θ a ρc b < enclosedMass θ a ρc z := by
  let f : ℝ → ℝ := fun x => x ^ 2 * θ x ^ 3
  have hc : ContinuousOn f (Icc 0 z) :=
    (continuous_id.continuousOn.pow 2).mul (h.differentiableOn.continuousOn.pow 3)
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb.2.le
    (hc.mono (Icc_subset_Icc hb.1 le_rfl))
  have hpos : 0 < ∫ x in b..z, f x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ hb.2
    intro x hx
    exact mul_pos (sq_pos_of_pos (hb.1.trans_lt hx.1))
      (pow_pos (h.positive x ⟨hb.1.trans hx.1.le, hx.2⟩) 3)
  have hj := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hb.1
    (hc.mono (Icc_subset_Icc le_rfl hb.2.le))
  rw [enclosedMass_eq_dimensionless θ ha, enclosedMass_eq_dimensionless θ ha]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (∫ x in (0 : ℝ)..b, f x) < ∫ x in (0 : ℝ)..z, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hi]
  exact lt_add_of_pos_right _ hpos

/-! ## C. The index-three length scale -/

/-- Length scale `a = √(K / (π G)) ρc^(-1/3)` of an index-three polytrope with pressure
coefficient `K`, Newton's constant `G` and central density `ρc`. The physical domain is
`0 < K`, `0 < G`, `0 < ρc`, where `a > 0` (`lengthScale_pos`). Elsewhere the value comes
from Mathlib's totalized `Real.sqrt` (zero on negative arguments) and real power, and has
no physical meaning. -/
@[expose] public noncomputable def lengthScale (K G ρc : ℝ) : ℝ :=
  √(K / (π * G)) * ρc ^ (-(1 / 3 : ℝ))

/-- The length scale is positive on the physical domain. -/
public lemma lengthScale_pos {K G ρc : ℝ} (hK : 0 < K) (hG : 0 < G) (hc : 0 < ρc) :
    0 < lengthScale K G ρc :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hK (mul_pos pi_pos hG))) (rpow_pos_of_pos hc _)

/-- For `K, G, ρc > 0` and `a = lengthScale K G ρc`, `a³ ρc = (K/(πG))^(3/2)`: for index
three, the volume factor exactly cancels the central density. -/
public lemma lengthScale_cubed_mul_density {K G ρc : ℝ} (hK : 0 < K) (hG : 0 < G)
    (hρ : 0 < ρc) : lengthScale K G ρc ^ 3 * ρc = (K / (π * G)) ^ (3 / 2 : ℝ) := by
  unfold lengthScale
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast hρ.le]
  norm_num [Real.rpow_neg_one, hρ.ne']

/-- **The radius shrinks as the central density grows.** For a fixed dimensionless surface
`z`, the physical radius `R = a z = √(K/(π G)) ρc^(-1/3) z` tends to `0` as `ρc → ∞`. -/
public theorem radius_tendsto_zero (K G z : ℝ) :
    Tendsto (fun ρc => lengthScale K G ρc * z) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  simpa [lengthScale] using (ht.const_mul (√(K / (π * G)))).mul_const z

/-! ## D. The ultra-relativistic electron gas and the mass formula -/

/-- Pressure coefficient `K = (3π²)^(1/3) ℏc / (4 m^(4/3))` of the ideal, cold,
ultra-relativistic electron gas, `P = K ρ^(4/3)` (Pols, equation (3.37)). Here `hc` stands
for `ℏ c` and `m = μₑ mᵤ` is the mass per electron. The physical domain is `0 < hc`,
`0 < m` (`electronPressureCoeff_pos`). -/
@[expose] public noncomputable def electronPressureCoeff (hc m : ℝ) : ℝ :=
  (3 * π ^ 2) ^ (1 / 3 : ℝ) * hc / (4 * m ^ (4 / 3 : ℝ))

/-- The electron-gas pressure coefficient is positive on the physical domain. -/
public lemma electronPressureCoeff_pos {hc m : ℝ} (hh : 0 < hc) (hm : 0 < m) :
    0 < electronPressureCoeff hc m := by
  unfold electronPressureCoeff
  positivity

private lemma massPrefactor {hc G m : ℝ} (hh : 0 < hc) (hG : 0 < G) (hm : 0 < m) :
    4 * π * (electronPressureCoeff hc m / (π * G)) ^ (3 / 2 : ℝ) =
      √(3 * π) / 2 * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  have align : electronPressureCoeff hc m / (π * G) =
      ((3 * π ^ 2) ^ (1 / 3 : ℝ) * (hc / G)) / ((4 * m ^ (4 / 3 : ℝ)) * π) := by
    unfold electronPressureCoeff
    ring
  rw [align, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ 4 * m ^ (4 / 3 : ℝ)) Real.pi_pos.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * π ^ 2), ← Real.rpow_mul hm.le]
  rw [show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num, Real.rpow_two,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq Real.pi_pos.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have aux (x : ℝ) (hx : 0 < x) : x ^ (3 / 2 : ℝ) = √x * x := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hx.ne', Real.sqrt_eq_rpow]
  have hfour : √(4 : ℝ) = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 2
    norm_num
  rw [aux 4 (by norm_num), aux π Real.pi_pos, hfour]
  field_simp
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- **Chandrasekhar mass formula** (Chandrasekhar 1931; Pols, equation (4.21)). Let `θ` be a
regular index-three profile with first zero `z` and surface flux `ω = -z² θ'(z)`, and let
`K` be the ultra-relativistic electron-gas coefficient. For every central density
`ρc > 0`, the star `ρ(r) = ρc θ(r/a)³` with `a = lengthScale K G ρc` and radius `R = a z`
has mass `M = (√(3π)/2) ω (ℏc/G)^(3/2) / m²`, which does not depend on `ρc`. -/
public theorem chandrasekharMass_of_regularProfile {θ : ℝ → ℝ} {z hc G m ρc : ℝ}
    (h : IsRegularProfile θ z) (hh : 0 < hc) (hG : 0 < G) (hm : 0 < m) (hρ : 0 < ρc) :
    enclosedMass θ (lengthScale (electronPressureCoeff hc m) G ρc) ρc z =
      √(3 * π) / 2 * (-(z ^ 2 * derivWithin θ (Icc 0 z) z)) * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  have hK := electronPressureCoeff_pos hh hm
  rw [enclosedMass_eq_dimensionless θ (lengthScale_pos hK hG hρ),
    h.massIntegral ⟨h.radius_pos.le, le_rfl⟩, mul_assoc (4 * π),
    lengthScale_cubed_mul_density hK hG hρ, massPrefactor hh hG hm]
  ring

end PhyslibExt.Astrophysics.WhiteDwarf
