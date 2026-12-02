/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import Physlib.Relativity.SpeedOfLight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Einstein's special-relativistic kinematics

Longitudinal coordinate time, rod and velocity laws for a standard Lorentz boost.

## i. Overview

The boost is a model assumption, not a derivation from the relativity postulates.
The frame with primed coordinates moves at signed speed `v` along the unprimed
`x` axis. The time coordinate of Physlib's boost matrix is `c * t`.
We use Physlib's Lorentz factor and prove agreement with its boost matrix.
Every physical result assumes a positive speed of light and a subluminal boost.
Coordinates may denote event differences, so their signs are unrestricted.
`boostTime` denotes the moving frame's coordinate time difference. For events
on one clock at rest in that frame, all three primed spatial differences vanish;
then its absolute value is the elapsed proper time. The longitudinal-rest
identities require only zero primed longitudinal difference and also apply to
spacelike separations with nonzero transverse differences.

## ii. Key results

- `boost_coordinates`: agreement with the canonical Lorentz boost
- `inverse_time`, `inverse_position`, `invariant_interval`: inverse and interval
- `time_dilation`, `time_dilation_eq_iff`: longitudinal-rest coordinate time and equality
- `length_contraction`, `simultaneity_iff`: simultaneous rod readings and events
- `velocity_denominator_pos`, `velocity_bound`, `velocity_eq_light_iff`: velocities

## iii. Table of contents

- A. Coordinate formulas and canonical boost
- B. Inverse boost and invariant interval
- C. Coordinate time, length contraction and simultaneity
- D. Composition of velocities

## iv. References

A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905),
891–921, §§3–5, DOI: 10.1002/andp.19053221004.
English translation: https://www.fourmilab.ch/etexts/einstein/specrel/www/.
The equality cases and signed endpoint formulations make the standard laws explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace EinsteinKinematics

open LorentzGroup
open Matrix

/-! ## A. Coordinate formulas and canonical boost -/

/-- Primed time for an event `(t,x)` under the standard boost. Physical use requires
`|v| < c`; outside that domain Physlib's totalized Lorentz factor is not a physical boost. -/
def boostTime (c : SpeedOfLight) (v t x : ℝ) : ℝ :=
  γ (v / c) * (t - v * x / (c : ℝ) ^ 2)

/-- Primed longitudinal position for the same standard boost and sign convention. -/
def boostPosition (c : SpeedOfLight) (v t x : ℝ) : ℝ :=
  γ (v / c) * (x - v * t)

/-- A subluminal physical speed has a subunit dimensionless boost parameter. -/
lemma subluminal_ratio (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) : |v / (c : ℝ)| < 1 := by
  rw [abs_div, abs_of_pos c.pos, div_lt_one c.pos]
  exact hv

private lemma gamma_pos (b : ℝ) (hb : |b| < 1) : 0 < γ b := by
  have h : 0 < 1 - b ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one b).2 hb
    linarith
  exact one_div_pos.mpr (Real.sqrt_pos.2 h)

private lemma gamma_sq_mul (b : ℝ) (hb : |b| < 1) : (γ b) ^ 2 * (1 - b ^ 2) = 1 := by
  rw [γ_sq b hb]
  exact one_div_mul_cancel (γ_det_not_zero b hb)

private lemma gamma_one_le (b : ℝ) (hb : |b| < 1) : 1 ≤ γ b := by
  have hp := gamma_pos b hb
  have hs := gamma_sq_mul b hb
  have hnon := sq_nonneg b
  nlinarith [sq_nonneg (γ b)]

private lemma gamma_eq_one (b : ℝ) (hb : |b| < 1) : γ b = 1 ↔ b = 0 := by
  constructor
  · intro h
    have hs := gamma_sq_mul b hb
    rw [h] at hs
    nlinarith [sq_nonneg b]
  · rintro rfl
    exact γ_zero

/-- The scalar coordinate formulas agree with Physlib's actual boost acting on `(ct,x)`. -/
lemma boost_coordinates (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    let p : (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim (fun _ => (c : ℝ) * t) (fun _ => x)
    (boost (0 : Fin 1) (v / c) (subluminal_ratio c v hv)).1 *ᵥ p =
      Sum.elim (fun _ => (c : ℝ) * boostTime c v t x)
        (fun _ => boostPosition c v t x) := by
  dsimp only
  funext j
  rcases j with j | j <;> fin_cases j
  all_goals
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, boostTime, boostPosition]
    field_simp
    ring

/-- In three spatial dimensions the same boost leaves both transverse coordinates unchanged. -/
lemma boost_coordinates_three (c : SpeedOfLight) (v t x y z : ℝ) (hv : |v| < c) :
    let p : (Fin 1 ⊕ Fin 3) → ℝ :=
      Sum.elim (fun _ => (c : ℝ) * t) ![x, y, z]
    (boost (0 : Fin 3) (v / c) (subluminal_ratio c v hv)).1 *ᵥ p =
      Sum.elim (fun _ => (c : ℝ) * boostTime c v t x)
        ![boostPosition c v t x, y, z] := by
  dsimp only
  funext j
  rcases j with j | j <;> fin_cases j
  all_goals
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      boost, boostTime, boostPosition]
  all_goals field_simp
  all_goals ring

/-! ## B. Inverse boost and invariant interval -/

/-- The inverse time formula for a subluminal boost. -/
theorem inverse_time (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    γ (v / c) * (boostTime c v t x + v * boostPosition c v t x / (c : ℝ) ^ 2) = t := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination t * hg

/-- The inverse longitudinal position formula. -/
theorem inverse_position (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    γ (v / c) * (boostPosition c v t x + v * boostTime c v t x) = x := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination x * hg

/-- Reversing the velocity undoes the time transformation. -/
lemma boostTime_inverse (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    boostTime c (-v) (boostTime c v t x) (boostPosition c v t x) = t := by
  simpa only [boostTime, neg_div, γ_neg, neg_mul, sub_neg_eq_add] using
    inverse_time c v t x hv

/-- Reversing the velocity undoes the position transformation. -/
lemma boostPosition_inverse (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    boostPosition c (-v) (boostTime c v t x) (boostPosition c v t x) = x := by
  simpa only [boostPosition, neg_div, γ_neg, neg_mul, sub_neg_eq_add] using
    inverse_position c v t x hv

/-- The signed longitudinal Minkowski interval is invariant, including spacelike differences. -/
theorem invariant_interval (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    (c : ℝ) ^ 2 * boostTime c v t x ^ 2 - boostPosition c v t x ^ 2 =
      (c : ℝ) ^ 2 * t ^ 2 - x ^ 2 := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination ((c : ℝ) ^ 2 * t ^ 2 - x ^ 2) * hg

/-! ## C. Coordinate time, length contraction and simultaneity -/

/-- Events at the same primed longitudinal coordinate satisfy this coordinate time relation.
For events on one clock at rest in the moving frame, the transverse differences
also vanish and this gives the usual time dilation. The identity itself allows
arbitrary transverse differences. -/
theorem time_dilation (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) : t = γ (v / c) * boostTime c v t x := by
  have h := inverse_time c v t x hv
  simpa [hx] using h.symm

/-- The absolute unprimed coordinate time difference is at least the moving-frame
coordinate time difference when the primed longitudinal difference vanishes. -/
lemma time_dilation_le (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) : |boostTime c v t x| ≤ |t| := by
  have habs : |t| = γ (v / c) * |boostTime c v t x| := by
    calc |t| = |γ (v / c) * boostTime c v t x| :=
          congrArg abs (time_dilation c v t x hv hx)
      _ = _ := by rw [abs_mul, abs_of_pos (gamma_pos _ (subluminal_ratio c v hv))]
  rw [habs]
  nlinarith [gamma_one_le (v / c) (subluminal_ratio c v hv), abs_nonneg (boostTime c v t x)]

/-- Equality of the absolute coordinate time differences occurs exactly at zero
boost or zero moving-frame coordinate time difference. -/
lemma time_dilation_eq_iff (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) :
    |t| = |boostTime c v t x| ↔ v = 0 ∨ boostTime c v t x = 0 := by
  have habs : |t| = γ (v / c) * |boostTime c v t x| := by
    calc |t| = |γ (v / c) * boostTime c v t x| :=
          congrArg abs (time_dilation c v t x hv hx)
      _ = _ := by rw [abs_mul, abs_of_pos (gamma_pos _ (subluminal_ratio c v hv))]
  rw [habs]
  rw [show γ (v / c) * |boostTime c v t x| = |boostTime c v t x| ↔
      γ (v / c) = 1 ∨ |boostTime c v t x| = 0 by
    constructor
    · intro h
      have : (γ (v / c) - 1) * |boostTime c v t x| = 0 := by nlinarith
      simpa only [sub_eq_zero, abs_eq_zero] using mul_eq_zero.mp this
    · rintro (h | h) <;> simp [h]]
  rw [gamma_eq_one _ (subluminal_ratio c v hv), div_eq_zero_iff, abs_eq_zero]
  simp

/-- Simultaneous unprimed endpoint readings give the contracted longitudinal rod length. -/
theorem length_contraction (c : SpeedOfLight) (v t x₁ x₂ : ℝ) (hv : |v| < c) :
    |x₂ - x₁| =
      |boostPosition c v t x₂ - boostPosition c v t x₁| / γ (v / c) := by
  have hp := gamma_pos (v / c) (subluminal_ratio c v hv)
  have he : boostPosition c v t x₂ - boostPosition c v t x₁ =
      γ (v / c) * (x₂ - x₁) := by unfold boostPosition; ring
  rw [he, abs_mul, abs_of_pos hp]
  field_simp

/-- An unconditional algebraic rewrite of the primed coordinate time formula at `t=0`.
Its interpretation as a physical boost requires `|v| < c`. -/
lemma simultaneity_time (c : SpeedOfLight) (v x : ℝ) :
    boostTime c v 0 x = -γ (v / c) * v * x / (c : ℝ) ^ 2 := by
  unfold boostTime
  ring

/-- Simultaneous events cease to be simultaneous exactly for nonzero boost and
nonzero separation along its axis. -/
lemma simultaneity_iff (c : SpeedOfLight) (v x : ℝ) (hv : |v| < c) :
    boostTime c v 0 x ≠ 0 ↔ v ≠ 0 ∧ x ≠ 0 := by
  rw [simultaneity_time]
  simp [gamma_pos (v / c) (subluminal_ratio c v hv) |>.ne']

/-- A fixed primed endpoint has unprimed position `v*t + X/γ` at time `t`. -/
lemma rest_endpoint_position (c : SpeedOfLight) (v t X : ℝ) (hv : |v| < c) :
    boostPosition c v t (v * t + X / γ (v / c)) = X := by
  have hp := (gamma_pos (v / c) (subluminal_ratio c v hv)).ne'
  unfold boostPosition
  field_simp
  ring

/-- Two rod endpoints measured at one unprimed time have contracted separation
when their primed longitudinal positions are the fixed rest coordinates `X₁,X₂`. -/
lemma rest_rod_length (c : SpeedOfLight) (v t x₁ x₂ X₁ X₂ : ℝ) (hv : |v| < c)
    (hx₁ : boostPosition c v t x₁ = X₁) (hx₂ : boostPosition c v t x₂ = X₂) :
    |x₂ - x₁| = |X₂ - X₁| / γ (v / c) := by
  simpa only [hx₁, hx₂] using length_contraction c v t x₁ x₂ hv

/-! ## D. Composition of velocities -/

/-- Longitudinal velocity in the moving frame. Physical use requires a subluminal
boost and a causal input velocity, which make the denominator positive. -/
def velocity (c : SpeedOfLight) (v u : ℝ) : ℝ :=
  (u - v) / (1 - u * v / (c : ℝ) ^ 2)

/-- The time-slope denominator is strictly positive even at both light-speed endpoints. -/
lemma velocity_denominator_pos (c : SpeedOfLight) (v u : ℝ)
    (hv : |v| < c) (hu : |u| ≤ c) : 0 < 1 - u * v / (c : ℝ) ^ 2 := by
  have hprod : |u * v| < (c : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |u| * |v| ≤ (c : ℝ) * |v| := mul_le_mul_of_nonneg_right hu (abs_nonneg v)
      _ < (c : ℝ) * c := mul_lt_mul_of_pos_left hv c.pos
      _ = (c : ℝ) ^ 2 := by ring
  have hlt : u * v < (c : ℝ) ^ 2 := lt_of_le_of_lt (le_abs_self _) hprod
  exact sub_pos.mpr ((div_lt_one (sq_pos_of_pos c.pos)).2 hlt)

/-- The speed identity behind preservation of the light cone. -/
lemma velocity_identity (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 =
      (1 - u ^ 2 / (c : ℝ) ^ 2) * (1 - v ^ 2 / (c : ℝ) ^ 2) /
        (1 - u * v / (c : ℝ) ^ 2) ^ 2 := by
  have hd := (velocity_denominator_pos c v u hv hu).ne'
  unfold velocity
  have hnum : (c : ℝ) ^ 2 - u * v ≠ 0 := by
    intro h
    apply hd
    field_simp
    simpa using h
  field_simp [hnum]
  ring

/-- A uniform affine worldline remains uniform with the stated velocity and intercept. -/
theorem velocity_worldline (c : SpeedOfLight) (v u x₀ t : ℝ)
    (hv : |v| < c) (hu : |u| ≤ c) :
    boostPosition c v t (x₀ + u * t) =
      velocity c v u * boostTime c v t (x₀ + u * t) +
        γ (v / c) * x₀ * (1 - v ^ 2 / (c : ℝ) ^ 2) /
          (1 - u * v / (c : ℝ) ^ 2) := by
  have hd := (velocity_denominator_pos c v u hv hu).ne'
  unfold boostPosition boostTime velocity
  have hnum : (c : ℝ) ^ 2 - u * v ≠ 0 := by
    intro h
    apply hd
    field_simp
    simpa using h
  have hnum' : (c : ℝ) ^ 2 - v * u ≠ 0 := by simpa only [mul_comm] using hnum
  field_simp [hnum, hnum']
  ring

/-- A causal longitudinal input velocity remains at most the speed of light. -/
theorem velocity_bound (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    |velocity c v u| ≤ c := by
  have hc := sq_pos_of_pos c.pos
  have hus : u ^ 2 ≤ (c : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) c.val_nonneg).2 hu
  have hvs : v ^ 2 < (c : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg v) c.val_nonneg).2 hv
  have ha : 0 ≤ 1 - u ^ 2 / (c : ℝ) ^ 2 :=
    sub_nonneg.mpr ((div_le_one hc).2 hus)
  have hb : 0 ≤ 1 - v ^ 2 / (c : ℝ) ^ 2 :=
    sub_nonneg.mpr ((div_le_one hc).2 (le_of_lt hvs))
  have h : 0 ≤ 1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 := by
    rw [velocity_identity c v u hv hu]
    exact div_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  exact abs_le_of_sq_le_sq ((div_le_one hc).1 (by linarith)) c.val_nonneg

/-- The transformed velocity is lightlike exactly when the input is lightlike. -/
lemma velocity_eq_light_iff (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    |velocity c v u| = c ↔ |u| = c := by
  have hc := sq_pos_of_pos c.pos
  have hvs : v ^ 2 < (c : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg v) c.val_nonneg).2 hv
  have hb : 1 - v ^ 2 / (c : ℝ) ^ 2 ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hc).2 hvs)).ne'
  have hd := (velocity_denominator_pos c v u hv hu).ne'
  have hsq : velocity c v u ^ 2 = (c : ℝ) ^ 2 ↔ u ^ 2 = (c : ℝ) ^ 2 := by
    have hzero : 1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 = 0 ↔
        1 - u ^ 2 / (c : ℝ) ^ 2 = 0 := by
      rw [velocity_identity c v u hv hu]
      simp only [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
      simp [hb, hd]
    simpa only [sub_eq_zero, eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hc.ne'] using hzero
  simpa only [sq_eq_sq_iff_abs_eq_abs, abs_of_pos c.pos] using hsq

/-- Strictly subluminal input remains strictly subluminal. -/
lemma velocity_lt_light (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| < c) :
    |velocity c v u| < c := by
  refine lt_of_le_of_ne (velocity_bound c v u hv hu.le) ?_
  intro h
  exact hu.ne ((velocity_eq_light_iff c v u hv hu.le).1 h)

/-- The forward light ray keeps its signed speed under every subluminal boost. -/
lemma velocity_light_pos (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    velocity c v (c : ℝ) = c := by
  have hd := (velocity_denominator_pos c v c hv (by simp [abs_of_pos c.pos])).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  field_simp

/-- The backward light ray also keeps its signed speed. -/
lemma velocity_light_neg (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    velocity c v (-(c : ℝ)) = -(c : ℝ) := by
  have hd := (velocity_denominator_pos c v (-c) hv (by simp [abs_of_pos c.pos])).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  field_simp
  ring

/-- Successive changes of frame compose by Einstein's collinear velocity law.
The composite frame moves at `(v+w)/(1+vw/c²)` relative to the original frame. -/
theorem velocity_composition (c : SpeedOfLight) (v w u : ℝ)
    (hv : |v| < c) (hw : |w| < c) (hu : |u| ≤ c) :
    velocity c w (velocity c v u) =
      velocity c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) u := by
  have he : velocity c (-w) v = (v + w) / (1 + v * w / (c : ℝ) ^ 2) := by
    simp only [velocity, mul_neg, neg_div, sub_neg_eq_add]
  rw [← he]
  have hnw : |-w| < (c : ℝ) := by simpa only [abs_neg] using hw
  have hcomp := velocity_lt_light c (-w) v hnw hv
  have hbound := velocity_bound c v u hv hu
  have hd₁ := (velocity_denominator_pos c v u hv hu).ne'
  have hd₂ := (velocity_denominator_pos c w (velocity c v u) hw hbound).ne'
  have hd₃ := (velocity_denominator_pos c (-w) v hnw hv.le).ne'
  have hd₄ := (velocity_denominator_pos c (velocity c (-w) v) u hcomp hu).ne'
  unfold velocity at hd₂ hd₄ ⊢
  apply (div_eq_iff hd₂).2
  rw [div_mul_eq_mul_div, eq_div_iff hd₄]
  have hnum₁ : (c : ℝ) ^ 2 - u * v ≠ 0 := by
    intro h
    apply hd₁
    field_simp
    simpa using h
  have hnum₃ : (c : ℝ) ^ 2 + v * w ≠ 0 := by
    intro h
    apply hd₃
    field_simp
    simpa using h
  field_simp [hnum₁, hnum₃]
  ring

/-- The velocity law is subtraction of rapidities. -/
theorem velocity_rapidity (c : SpeedOfLight) (a b : ℝ) :
    velocity c ((c : ℝ) * Real.tanh b) ((c : ℝ) * Real.tanh a) =
      (c : ℝ) * Real.tanh (a - b) := by
  have ha : |(c : ℝ) * Real.tanh a| < c := by
    rw [abs_mul, abs_of_pos c.pos]
    simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one a) c.pos
  have hb : |(c : ℝ) * Real.tanh b| < c := by
    rw [abs_mul, abs_of_pos c.pos]
    simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one b) c.pos
  have hd := (velocity_denominator_pos c _ _ hb ha.le).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_sub, Real.cosh_sub]
  have hab : Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b ≠ 0 := by
    rw [← Real.cosh_sub]
    exact (Real.cosh_pos (a - b)).ne'
  field_simp [hab, (Real.cosh_pos a).ne', (Real.cosh_pos b).ne']

/-- In the `w_ξ = 0` specialization of Einstein's transverse motion law, `x'=0`
and `η=w*t'` give longitudinal speed `v` and transverse speed `w/γ`.
Here `y` is the unprimed transverse coordinate and equals the primed `η` by
`boost_coordinates_three`. This statement treats the zero primed longitudinal
velocity case of §5; the general `w_ξ ≠ 0` law is outside its scope. -/
theorem transverse_worldline (c : SpeedOfLight) (v w t x y : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) (hy : y = w * boostTime c v t x) :
    x = v * t ∧ y = (w / γ (v / c)) * t := by
  have hp := (gamma_pos (v / c) (subluminal_ratio c v hv)).ne'
  constructor
  · unfold boostPosition at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hp)
  · calc y = w * boostTime c v t x := hy
      _ = (w / γ (v / c)) * (γ (v / c) * boostTime c v t x) := by field_simp
      _ = (w / γ (v / c)) * t := by rw [← time_dilation c v t x hv hx]

private lemma boostTime_rapidity (c : SpeedOfLight) (a t x : ℝ) :
    boostTime c ((c : ℝ) * Real.tanh a) t x =
      Real.cosh a * t - Real.sinh a * x / c := by
  unfold boostTime
  have hβ : (c : ℝ) * Real.tanh a / c = Real.tanh a := by field_simp
  rw [hβ, γ_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne']

private lemma boostPosition_rapidity (c : SpeedOfLight) (a t x : ℝ) :
    boostPosition c ((c : ℝ) * Real.tanh a) t x =
      Real.cosh a * x - (c : ℝ) * Real.sinh a * t := by
  unfold boostPosition
  have hβ : (c : ℝ) * Real.tanh a / c = Real.tanh a := by field_simp
  rw [hβ, γ_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne']

private lemma boostTime_add_rapidity (c : SpeedOfLight) (a b t x : ℝ) :
    boostTime c ((c : ℝ) * Real.tanh b)
      (boostTime c ((c : ℝ) * Real.tanh a) t x)
      (boostPosition c ((c : ℝ) * Real.tanh a) t x) =
        boostTime c ((c : ℝ) * Real.tanh (a + b)) t x := by
  simp only [boostTime_rapidity, boostPosition_rapidity, Real.cosh_add, Real.sinh_add]
  field_simp
  ring

private lemma boostPosition_add_rapidity (c : SpeedOfLight) (a b t x : ℝ) :
    boostPosition c ((c : ℝ) * Real.tanh b)
      (boostTime c ((c : ℝ) * Real.tanh a) t x)
      (boostPosition c ((c : ℝ) * Real.tanh a) t x) =
        boostPosition c ((c : ℝ) * Real.tanh (a + b)) t x := by
  simp only [boostTime_rapidity, boostPosition_rapidity, Real.cosh_add, Real.sinh_add]
  field_simp
  ring

private lemma speed_of_rapidity (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    (c : ℝ) * Real.tanh (Real.artanh (v / c)) = v := by
  rw [Real.tanh_artanh (abs_lt.mp (subluminal_ratio c v hv))]
  field_simp

private lemma composite_rapidity (c : SpeedOfLight) (v w : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    (c : ℝ) * Real.tanh (Real.artanh (v / c) + Real.artanh (w / c)) =
      (v + w) / (1 + v * w / (c : ℝ) ^ 2) := by
  have h := velocity_rapidity c (Real.artanh (v / c)) (-Real.artanh (w / c))
  simp only [Real.tanh_neg, mul_neg, sub_neg_eq_add] at h
  rw [speed_of_rapidity c v hv, speed_of_rapidity c w hw] at h
  simpa only [velocity, mul_neg, neg_div, sub_neg_eq_add] using h.symm

/-- The time components of two successive collinear boosts equal the boost with
Einstein's composed speed, not merely a composition of formal velocity fractions. -/
theorem boostTime_composition (c : SpeedOfLight) (v w t x : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    boostTime c w (boostTime c v t x) (boostPosition c v t x) =
      boostTime c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) t x := by
  have h := boostTime_add_rapidity c (Real.artanh (v / c)) (Real.artanh (w / c)) t x
  simpa only [speed_of_rapidity c v hv, speed_of_rapidity c w hw,
    composite_rapidity c v w hv hw] using h

/-- The position components of successive collinear boosts obey the same composition law. -/
theorem boostPosition_composition (c : SpeedOfLight) (v w t x : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    boostPosition c w (boostTime c v t x) (boostPosition c v t x) =
      boostPosition c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) t x := by
  have h := boostPosition_add_rapidity c (Real.artanh (v / c)) (Real.artanh (w / c)) t x
  simpa only [speed_of_rapidity c v hv, speed_of_rapidity c w hw,
    composite_rapidity c v w hv hw] using h

end EinsteinKinematics
