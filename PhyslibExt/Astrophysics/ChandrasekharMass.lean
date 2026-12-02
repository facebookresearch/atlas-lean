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
# The mass of an index-three Lane–Emden profile

## 1. Model

The mass inside a sphere is the integral of its density against the volume element
`4 * π * r ^ 2`. The density in this file is the cube of the dimensionless Lane–Emden
profile times the central density. The electron gas is ideal, cold and ultra-relativistic;
its polytropic coefficient is the one in O. R. Pols, *Stellar Structure and Evolution*
(2011), equations (3.37) and (4.21).

The mass computation is conditional on a regular profile. It is not an existence or
uniqueness theorem for the singular initial-value problem, or a bound for the full
(non-ultra-relativistic) equation of state.
-/

open Set MeasureTheory Real Filter
open scoped Topology

namespace PhyslibExt.Astrophysics.WhiteDwarf

/-- Mass inside the dimensionless radius `b`, with length scale `a`, central density
`ρc` and index-three profile `θ`. Integration is in the physical radius. -/
@[expose] public noncomputable def enclosedMass (θ : ℝ → ℝ) (a ρc b : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..a * b, 4 * π * r ^ 2 * (ρc * θ (r / a) ^ 3)

/-- Changing variables to the dimensionless radius separates the scale `a ^ 3 * ρc`
from the shape of the density profile. -/
public lemma enclosedMass_eq_dimensionless (θ : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (ρc b : ℝ) :
    enclosedMass θ a ρc b = 4 * π * a ^ 3 * ρc * (∫ x in (0 : ℝ)..b, x ^ 2 * θ x ^ 3) := by
  let f : ℝ → ℝ := fun x => x ^ 2 * θ x ^ 3
  unfold enclosedMass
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

/-- A normalized index-three Lane–Emden profile up to its first zero `z`. The flux is
`-x² θ'(x)`; the derivative at the surface is taken from inside the star. Its continuity
up to the boundary is part of regularity, not an assumed value of the mass. -/
public structure IsRegularProfile (θ : ℝ → ℝ) (z : ℝ) : Prop where
  radius_pos : 0 < z
  differentiableOn : DifferentiableOn ℝ θ (Icc 0 z)
  center : θ 0 = 1
  positive : ∀ x ∈ Ico 0 z, 0 < θ x
  surface : θ z = 0
  slope_center : derivWithin θ (Icc 0 z) 0 = 0
  flux_continuousOn : ContinuousOn (fun x => -(x ^ 2 * derivWithin θ (Icc 0 z) x)) (Icc 0 z)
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

/-- Length scale of an index-three polytrope with pressure coefficient `K`, Newton's
constant `G` and central density `ρc`. -/
@[expose] public noncomputable def lengthScale (K G ρc : ℝ) : ℝ :=
  √(K / (π * G)) * ρc ^ (-(1 / 3 : ℝ))

/-- For index three, the volume factor exactly cancels the central density. -/
public lemma lengthScale_cubed_mul_density {K G ρc : ℝ} (hK : 0 < K) (hG : 0 < G)
    (hρ : 0 < ρc) : lengthScale K G ρc ^ 3 * ρc = (K / (π * G)) ^ (3 / 2 : ℝ) := by
  unfold lengthScale
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast hρ.le]
  norm_num [Real.rpow_neg_one, hρ.ne']

/-- The surface radius of a fixed dimensionless profile shrinks to zero as its
central density tends to infinity. -/
public theorem radius_tendsto_zero (K G z : ℝ) :
    Tendsto (fun ρc => lengthScale K G ρc * z) atTop (𝓝 0) := by
  have ht := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
  simpa [lengthScale] using (ht.const_mul (√(K / (π * G)))).mul_const z

/-- A profile truncated before its first zero contains strictly less mass. Positivity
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

/-- Polytropic pressure coefficient from the ultra-relativistic electron gas;
`hc` denotes `ℏ c`, and `m` is the mass per electron `μₑ mᵤ`. -/
@[expose] public noncomputable def electronPressureCoeff (hc m : ℝ) : ℝ :=
  (3 * π ^ 2) ^ (1 / 3 : ℝ) * hc / (4 * m ^ (4 / 3 : ℝ))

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

/-- **Chandrasekhar mass formula**, conditional on a regular index-three profile.
The mass on the left is the physical density integral up to the first zero. The right
side contains the surface flux, `ℏ c`, `G`, and the mass per electron, but no central
density. See Pols, *Stellar Structure and Evolution*, equations (3.37) and (4.21). -/
public theorem chandrasekharMass_of_regularProfile {θ : ℝ → ℝ} {z hc G m ρc : ℝ}
    (h : IsRegularProfile θ z) (hh : 0 < hc) (hG : 0 < G) (hm : 0 < m) (hρ : 0 < ρc) :
    enclosedMass θ (lengthScale (electronPressureCoeff hc m) G ρc) ρc z =
      √(3 * π) / 2 * (-(z ^ 2 * derivWithin θ (Icc 0 z) z)) * (hc / G) ^ (3 / 2 : ℝ) / m ^ 2 := by
  let K := electronPressureCoeff hc m
  have hK : 0 < K := by dsimp [K, electronPressureCoeff]; positivity
  have ha : 0 < lengthScale K G ρc := by unfold lengthScale; positivity
  rw [enclosedMass_eq_dimensionless θ ha, h.massIntegral ⟨h.radius_pos.le, le_rfl⟩,
    mul_assoc (4 * π),
    lengthScale_cubed_mul_density hK hG hρ, massPrefactor hh hG hm]
  ring

end PhyslibExt.Astrophysics.WhiteDwarf
