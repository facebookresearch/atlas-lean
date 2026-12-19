/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.Uniqueness
public import PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Free-electron plasma dispersion

A displaced electron slab and a transverse electromagnetic wave have the same plasma cutoff.

## i. Overview

The positive parameters are in SI units. The electron charge is `-q`; the ions are fixed.
For a transverse mode travelling along the `z` axis, the two electric components are arbitrary
complex amplitudes (so elliptical polarization is included). The two components of the magnetic
field are recorded in the basis rotated by a quarter turn about `z`. In these coordinates the
first-order Maxwell and electron equations decouple component by component. We differentiate the
*real fields*, not just an assumed equation for their wavenumber. Their longitudinal components
and transverse spatial derivatives vanish, so both divergence equations hold identically.

## ii. Key results

- `slab_field_of_gauss` integrates the linearized charge density with zero exterior data.
- `longitudinal_oscillation` gives the restoring field and trajectory from Gauss and Newton laws.
- `transverse_wave_operators` computes divergence, curl and time derivatives in three dimensions.
- `transverseSolution_iff` characterizes solutions of the first-order equations.
- `propagating_roots`, `evanescent_roots`, and `bounded_evanescent_branch` distinguish the cutoff
  and the sign selected by a gas occupying the positive half-space.
- `propagating_velocities` differentiates the positive-frequency branch on both sides of zero.

## iii. Table of contents

- A. Slab oscillation
- B. Real transverse waves and their dispersion
- C. Propagating and evanescent branches
- D. Phase and group velocities

## iv. References

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. II,
  New Millennium Edition (2010), [§7-3](https://www.feynmanlectures.caltech.edu/II_07.html#Ch7-S3)
  and [§§32-6–7](https://www.feynmanlectures.caltech.edu/II_32.html#Ch32-S6).
-/

@[expose] public section

noncomputable section

namespace PhyslibExt.Electromagnetism.FreeElectronPlasma

open ClassicalMechanics Complex

/-! ## A. Slab oscillation -/

/-- A cold, collisionless electron gas on a fixed neutralizing background, specified by four
strictly positive real SI parameters; the charge of an electron is minus the charge magnitude.
Sources: Feynman, Leighton and Sands, Vol. II, §§7-3 and 32-7. -/
structure Gas where
  /-- Equilibrium number of free electrons per unit volume, strictly positive.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3. -/
  density : {x : ℝ // 0 < x}
  /-- Positive elementary charge magnitude; the electrons carry its negative.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3. -/
  charge : {x : ℝ // 0 < x}
  /-- Positive mass of one electron.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3. -/
  mass : {x : ℝ // 0 < x}
  /-- Positive vacuum permittivity in the electric force and displacement-current laws.
Sources: Feynman, Leighton and Sands, Vol. II, §§7-3 and 32-7. -/
  permittivity : {x : ℝ // 0 < x}

/-- The uniform slab of a gas with positive density `N`, charge magnitude `q`, mass `m` and
permittivity `ε` is modeled by the Physlib oscillator of mass `m` and stiffness `N q² / ε`.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3, Eqs. (7.16)–(7.25). -/
def Gas.slab (G : Gas) : HarmonicOscillator where
  m := G.mass.val
  k := G.density.val * G.charge.val ^ 2 / G.permittivity.val
  m_pos := G.mass.property
  k_pos := div_pos (mul_pos G.density.property (sq_pos_of_pos G.charge.property))
    G.permittivity.property

/-- For a gas with positive `N,q,m,ε`, the slab's positive angular frequency is `√(Nq²/(εm))`.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3, Eqs. (7.24)–(7.25). -/
theorem plasma_frequency (G : Gas) :
    G.slab.ω =
      Real.sqrt (G.density.val * G.charge.val ^ 2 / (G.permittivity.val * G.mass.val)) := by
  simp only [HarmonicOscillator.ω, Gas.slab, div_div]

private lemma frequency_sq (G : Gas) :
    G.slab.ω ^ 2 = G.density.val * G.charge.val ^ 2 / (G.permittivity.val * G.mass.val) := by
  rw [G.slab.ω_sq]
  simp only [Gas.slab, div_div]

/-- At a fixed time, let `s(x)` be the differentiable displacement profile and `E(x)` the
one-dimensional differentiable electric field of a gas with positive parameters `N,q,m,ε`.
If both vanish at an exterior point `x₀`, and Gauss's law with linearized charge density gives
`ε E' = N q s'` everywhere, then `E(x) = N q s(x)/ε` for every `x`.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3; the spatial integration is derived here. -/
lemma slab_field_of_gauss (G : Gas) {s E : ℝ → ℝ} (hs : Differentiable ℝ s)
    (hE : Differentiable ℝ E) {x₀ : ℝ} (hs₀ : s x₀ = 0) (hE₀ : E x₀ = 0)
    (hρ : ∀ x, G.permittivity.val * deriv E x = (G.density.val * G.charge.val) * deriv s x)
    (x : ℝ) : E x = G.density.val * G.charge.val * s x / G.permittivity.val := by
  let residual := fun y => G.permittivity.val * E y - (G.density.val * G.charge.val) * s y
  have h y : HasDerivAt residual 0 y := by
    have d := ((hE y).hasDerivAt.const_mul G.permittivity.val).fun_sub
      ((hs y).hasDerivAt.const_mul (G.density.val * G.charge.val))
    simpa only [residual, hρ, sub_self] using! d
  have eq := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt) (fun y => (h y).deriv) x x₀
  apply (eq_div_iff G.permittivity.property.ne').2
  simpa [residual, hE₀, hs₀, sub_eq_zero, mul_comm] using eq

open scoped ContDiff in
private lemma smooth_slab {s : Time → EuclideanSpace ℝ (Fin 1)} {a : ℝ}
    (hs : Differentiable ℝ s) (hv : Differentiable ℝ (Time.deriv s))
    (ha : ∀ t, Time.deriv (Time.deriv s) t = a • s t) : ContDiff ℝ ∞ s := by
  let f := fun u : ℝ => s (Time.toRealCLE.symm u)
  let v := fun u : ℝ => Time.deriv s (Time.toRealCLE.symm u)
  have hf u : HasDerivAt f (v u) u := Time.hasDerivAt_comp_toRealCLE_symm s u (hs _)
  have hv' u : HasDerivAt v (a • f u) u := by
    simpa only [ha] using Time.hasDerivAt_comp_toRealCLE_symm (Time.deriv s) u (hv _)
  have upgrade {n : ℕ} {g d : ℝ → EuclideanSpace ℝ (Fin 1)} (hg : ∀ u, HasDerivAt g (d u) u)
      (hd : ContDiff ℝ n d) : ContDiff ℝ (n + 1 : ℕ) g := by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hg u).differentiableAt, by simp, ?_⟩
    rwa [show deriv g = d from funext (fun u => (hg u).deriv)]
  have allOrders (n : ℕ) : ContDiff ℝ n f ∧ ContDiff ℝ n v := by
    induction n with
    | zero => exact
        ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u => (hv' u).continuousAt)⟩
    | succ n ih => exact ⟨upgrade hf ih.2, upgrade hv' (ih.1.const_smul a)⟩
  have h := (contDiff_infty.mpr fun n => (allOrders n).1).comp Time.toRealCLE.contDiff
  simpa [f, Function.comp_def] using h

/-- For positive `N,q,m,ε`, suppose a one-dimensional slab displacement `s` and its velocity are
differentiable and `s` and the field `E` obey the sheet Gauss law `ε E = N q s` (zero exterior
field) and Newton law `m s'' = -q E` at
each time. Then `E = (N q/ε)s`, `m s'' = -(N q²/ε)s`, and the motion is the sinusoidal slab
trajectory at its plasma frequency with initial data `s(0), s'(0)`, including zero initial data.
Sources: Feynman, Leighton and Sands, Vol. II, §7-3, Eqs. (7.16)–(7.25); the initial-value
form uses Physlib's uniqueness theorem for the harmonic oscillator. -/
theorem longitudinal_oscillation (G : Gas) (s E : Time → EuclideanSpace ℝ (Fin 1))
    (hx : Differentiable ℝ s) (hv : Differentiable ℝ (Time.deriv s))
    (hGauss : ∀ t, G.permittivity.val • E t = (G.density.val * G.charge.val) • s t)
    (hNewton : ∀ t, G.mass.val • Time.deriv (Time.deriv s) t = -G.charge.val • E t) :
    (∀ t, E t = (G.density.val * G.charge.val / G.permittivity.val) • s t) ∧
    (∀ t, G.mass.val • Time.deriv (Time.deriv s) t = -G.slab.k • s t) ∧
    s = fun t => Real.cos (G.slab.ω * t.val) • s 0 +
      (Real.sin (G.slab.ω * t.val) / G.slab.ω) • Time.deriv s 0 := by
  have hE t := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => G.permittivity.val⁻¹ • x) (hGauss t)
  have field t : E t = (G.density.val * G.charge.val / G.permittivity.val) • s t := by
    simpa [smul_smul, G.permittivity.property.ne', div_eq_mul_inv, mul_comm] using hE t
  have force t : G.mass.val • Time.deriv (Time.deriv s) t = -G.slab.k • s t := by
    rw [hNewton, field, smul_smul]
    congr 1
    unfold Gas.slab
    ring
  have hs := smooth_slab (a := -G.slab.k / G.mass.val) hx hv (fun t => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => G.mass.val⁻¹ • x) (force t)
    simpa [smul_smul, G.mass.property.ne', div_eq_mul_inv, mul_comm] using h)
  refine ⟨field, force, ?_⟩
  let ic : HarmonicOscillator.InitialConditions := ⟨s 0, Time.deriv s 0⟩
  apply HarmonicOscillator.InitialConditions.trajectories_unique G.slab ic s hs
  refine ⟨(G.slab.equationOfMotion_iff_newtons_2nd_law s hs).2 (fun t => ?_), rfl, rfl⟩
  rw [G.slab.force_eq_linear]
  exact force t

/-! ## B. Real transverse waves and their dispersion -/

/-- For real angular frequency `ω`, time `t` and depth `z`, complex wavenumber `k` and scalar
component amplitude `a`, the real electric, magnetic or velocity component `Re(a exp(i(ωt-kz)))`.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; the sign convention is `+iωt`. -/
def wave (ν : ℝ) (k a : ℂ) (t z : ℝ) : ℝ :=
  (a * exp (I * ν * t + (-I * k) * z)).re

private lemma dt_wave (ν : ℝ) (k a : ℂ) (t z : ℝ) :
    deriv (fun u => wave ν k a u z) t = wave ν k (I * ν * a) t z := by
  have hp := ((hasDerivAt_id (t : ℂ)).const_mul (I * ν)).add_const ((-I * k) * z)
  have h := (hp.cexp.const_mul a).real_of_complex
  simpa [wave, mul_assoc, mul_comm, mul_left_comm] using h.deriv

private lemma dz_wave (ν : ℝ) (k a : ℂ) (t z : ℝ) :
    deriv (wave ν k a t) z = wave ν k ((-I * k) * a) t z := by
  have hp := ((hasDerivAt_id (z : ℂ)).const_mul (-I * k)).const_add (I * ν * t)
  have h := (hp.cexp.const_mul a).real_of_complex
  unfold wave
  simpa [mul_assoc, mul_comm, mul_left_comm] using h.deriv

/-- For any real frequency and complex wavenumber and transverse amplitudes `a,b`, take the
three-dimensional real field `(wave a, wave b, 0)`, independent of `x,y`. At every spacetime
point its divergence is zero. Its curl is the quarter-turn of the transverse components with
amplitudes multiplied by `-ik`, and its time derivative multiplies both amplitudes by `iω`.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; component derivatives derived here. -/
lemma transverse_wave_operators (ν : ℝ) (k a b : ℂ) (t x y z : ℝ) :
    let F := fun (u _ _ w : ℝ) => ![wave ν k a u w, wave ν k b u w, 0]
    SeparableVacuumMaxwell.spaceDivergence F t x y z = 0 ∧
    SeparableVacuumMaxwell.spaceCurl F t x y z =
      ![-wave ν k (-I * k * b) t z, wave ν k (-I * k * a) t z, 0] ∧
    SeparableVacuumMaxwell.timeDerivativeComponent F t x y z =
      ![wave ν k (I * ν * a) t z, wave ν k (I * ν * b) t z, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SeparableVacuumMaxwell.spaceDivergence]
  · simp [SeparableVacuumMaxwell.spaceCurl, dz_wave]
  · funext i
    fin_cases i <;> simp [SeparableVacuumMaxwell.timeDerivativeComponent, dt_wave]

private lemma wave_scale (r : ℝ) (ν : ℝ) (k a : ℂ) (t z : ℝ) :
    r * wave ν k a t z = wave ν k (r * a) t z := by
  simp [wave, mul_assoc]

private lemma wave_add (ν : ℝ) (k a b : ℂ) (t z : ℝ) :
    wave ν k a t z + wave ν k b t z = wave ν k (a + b) t z := by
  simp [wave, add_mul]

private lemma wave_eq_iff {ν : ℝ} (hω : 0 < ν) (k a b : ℂ) :
    (∀ t z, wave ν k a t z = wave ν k b t z) ↔ a = b := by
  refine ⟨fun h => ?_, fun h _ _ => by rw [h]⟩
  have hr := h 0 0
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext (fun t => h t 0))
  change deriv (fun t => wave ν k a t 0) 0 = deriv (fun t => wave ν k b t 0) 0 at hd
  rw [dt_wave, dt_wave] at hd
  apply Complex.ext
  · simpa [wave] using hr
  · have him : a.im = b.im ∨ ν = 0 := by simpa [wave, Complex.mul_re, Complex.mul_im] using hd
    exact him.resolve_right hω.ne'

/-- The transverse real-field equations for positive gas parameters, positive vacuum speed `c`,
real `ω` and complex `k`, with electric polarization `A : Fin 2 → ℂ` and zero longitudinal fields.
Write `E = wave Aᵢ`, `B = wave ((k/ω)Aᵢ)` in the rotated transverse basis, and electron velocity
`v = wave ((iq/(mω))Aᵢ)`. At all times and depths the component equations are
`∂z E = -∂t B`, `m ∂t v = -q E`, and `-c² ∂z B = -Nq v/ε + ∂t E` (current `j = -Nqv`).
Division is total in Lean; the dispersion theorem requires `ω > 0` and `A ≠ 0`.
Sources: Feynman, Leighton and Sands, Vol. II, §§7-3 and 32-6–7; reduction derived here. -/
def TransverseSolution (G : Gas) (c : SpeedOfLight) (ν : ℝ) (k : ℂ) (A : Fin 2 → ℂ) : Prop :=
  ∀ i, let E := wave ν k (A i)
       let B := wave ν k (k / ν * A i)
       let v := wave ν k (I * G.charge.val / (G.mass.val * ν) * A i)
       (∀ t z, deriv (E t) z = (-1 : ℝ) * deriv (fun u => B u z) t) ∧
       (∀ t z, G.mass.val * deriv (fun u => v u z) t = -G.charge.val * E t z) ∧
       (∀ t z, (-(c.val ^ 2)) * deriv (B t) z =
         (-G.density.val * G.charge.val / G.permittivity.val) * v t z + deriv (fun u => E u z) t)

/-- In a gas with positive `N,q,m,ε` and positive vacuum speed `c`, a transverse mode of positive
real frequency `ω`, complex wavenumber `k` and nonzero complex transverse polarization `A` solves
the linear Maxwell–electron equations exactly when `c²k² = ω² - ωₚ²`, with `ωₚ = √(Nq²/(εm))`.
Sources: Feynman, Leighton and Sands, Vol. II, §§7-3, 32-6–7, Eqs. (7.25), (32.38), (32.50)–(32.51);
the equivalence for both complex branches is derived here. -/
theorem transverseSolution_iff (G : Gas) (c : SpeedOfLight) {ν : ℝ} (hω : 0 < ν) (k : ℂ)
    {A : Fin 2 → ℂ} (hA : A ≠ 0) :
    TransverseSolution G c ν k A ↔ (c.val : ℂ) ^ 2 * k ^ 2 = (ν : ℂ) ^ 2 - (G.slab.ω : ℂ) ^ 2 := by
  have hw : (ν : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hm : (G.mass.val : ℂ) ≠ 0 := by exact_mod_cast G.mass.property.ne'
  have he : (G.permittivity.val : ℂ) ≠ 0 := by exact_mod_cast G.permittivity.property.ne'
  have hp : (G.slab.ω : ℂ) ^ 2 = (G.density.val : ℂ) * G.charge.val ^ 2 /
      (G.permittivity.val * G.mass.val) := by exact_mod_cast frequency_sq G
  unfold TransverseSolution
  simp only [dt_wave, dz_wave, wave_scale, wave_add, wave_eq_iff hω]
  push_cast
  have faraday (a : ℂ) : -I * k * a = -1 * (I * ν * (k / ν * a)) := by
    field_simp [hw]
  have newton (a : ℂ) : (G.mass.val : ℂ) * (I * ν * (I * G.charge.val /
      (G.mass.val * ν) * a)) = -G.charge.val * a := by
    field_simp [hw, hm]
    ring_nf
    simp [I_sq]
  have amp (a : ℂ) : (-(c.val : ℂ) ^ 2) * (-I * k * (k / ν * a)) -
      ((-G.density.val * G.charge.val / G.permittivity.val : ℂ) *
        (I * G.charge.val / (G.mass.val * ν) * a) + I * ν * a) =
      I / ν * a * ((c.val : ℂ) ^ 2 * k ^ 2 - ((ν : ℂ) ^ 2 - (G.slab.ω : ℂ) ^ 2)) := by
    rw [hp]
    field_simp [hw, hm, he]
    ring
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
      by_contra! ha
      exact hA (funext ha)
    have hz := mul_eq_zero.mp ((amp (A i)).symm.trans (sub_eq_zero.mpr (h i).2.2))
    exact sub_eq_zero.mp (hz.resolve_left (mul_ne_zero (div_ne_zero I_ne_zero hw) hi))
  · intro h i
    refine ⟨faraday _, newton _, sub_eq_zero.mp ?_⟩
    rw [amp, h, sub_self, mul_zero]

/-- For positive real frequency `ω`, any complex `k`, a positive vacuum speed `c` and positive gas
parameters, dispersion is equivalent to the squared-index law `c²k²/ω² = 1 - ωₚ²/ω²`.
Sources: Feynman, Leighton and Sands, Vol. II, §32-7, Eqs. (32.50)–(32.51), at zero damping. -/
lemma dispersion_iff_index (G : Gas) (c : SpeedOfLight) {ν : ℝ} (hω : 0 < ν) (k : ℂ) :
    (c.val : ℂ) ^ 2 * k ^ 2 = (ν : ℂ) ^ 2 - (G.slab.ω : ℂ) ^ 2 ↔
    (c.val : ℂ) ^ 2 * k ^ 2 / (ν : ℂ) ^ 2 = 1 - (G.slab.ω : ℂ) ^ 2 / (ν : ℂ) ^ 2 := by
  have hw : (ν : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  field_simp [hw]

/-! ## C. Propagating and evanescent branches -/

private lemma roots {c k a d : ℂ} (hc : c ≠ 0) (ha : c ^ 2 * a ^ 2 = d) :
    c ^ 2 * k ^ 2 = d ↔ k = a ∨ k = -a := by
  rw [← ha, mul_right_inj' (pow_ne_zero 2 hc), sq_eq_sq_iff_eq_or_eq_neg]

/-- For positive gas parameters, positive speed `c` and `ω ≥ ωₚ`, the complex dispersion roots
are exactly the two real values `±√(ω²-ωₚ²)/c`. They coincide at zero when `ω = ωₚ`.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; both roots derived here at zero damping. -/
theorem propagating_roots (G : Gas) (c : SpeedOfLight) {ν : ℝ} (h : G.slab.ω ≤ ν) (k : ℂ) :
    let r := Real.sqrt (ν ^ 2 - G.slab.ω ^ 2) / c.val
    (c.val : ℂ) ^ 2 * k ^ 2 = (ν : ℂ) ^ 2 - (G.slab.ω : ℂ) ^ 2 ↔ k = (r : ℂ) ∨ k = -(r : ℂ) := by
  dsimp only
  apply roots (by exact_mod_cast c.pos.ne')
  have hsq := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ G.slab.ω_pos.le h 2))
  exact_mod_cast (show c.val ^ 2 * (Real.sqrt (ν ^ 2 - G.slab.ω ^ 2) / c.val) ^ 2 =
    ν ^ 2 - G.slab.ω ^ 2 by rw [div_pow, hsq]; field_simp [c.pos.ne'])

/-- For positive gas parameters, positive speed `c` and `0 < ω < ωₚ`, `κ = √(ωₚ²-ω²)/c` is
positive and the complex dispersion roots are exactly `+iκ` and `-iκ`.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; both roots derived here at zero damping. -/
theorem evanescent_roots (G : Gas) (c : SpeedOfLight) {ν : ℝ} (hω : 0 < ν) (h : ν < G.slab.ω)
    (k : ℂ) : let κ := Real.sqrt (G.slab.ω ^ 2 - ν ^ 2) / c.val
    0 < κ ∧ ((c.val : ℂ) ^ 2 * k ^ 2 = (ν : ℂ) ^ 2 - (G.slab.ω : ℂ) ^ 2 ↔
      k = I * κ ∨ k = -(I * κ)) := by
  have hd : 0 < G.slab.ω ^ 2 - ν ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hω.le G.slab.ω_pos.le).2 h)
  refine ⟨div_pos (Real.sqrt_pos.2 hd) c.pos, roots (by exact_mod_cast c.pos.ne') ?_⟩
  have hs : ((Real.sqrt (G.slab.ω ^ 2 - ν ^ 2) : ℝ) : ℂ) ^ 2 =
      (G.slab.ω : ℂ) ^ 2 - (ν : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hd.le
  push_cast
  rw [mul_pow, I_sq, div_pow, hs]
  field_simp [show (c.val : ℂ) ≠ 0 by exact_mod_cast c.pos.ne']
  ring

/-- For real `b,ω,t,z` and complex amplitude `a`, the real field at `k = i b` equals its temporal
oscillation at zero depth times `exp(b z)`; in particular `b = -κ` gives `exp(-κ z)`.
Sources: Feynman, Leighton and Sands, Vol. II, §32-6, Eq. (32.38); sign conversion derived here. -/
lemma imaginary_wave (ν b : ℝ) (a : ℂ) (t z : ℝ) :
    wave ν (I * b) a t z = Real.exp (b * z) * wave ν 0 a t 0 := by
  have hi : -I * (I * (b : ℂ)) = b := by rw [neg_mul, ← mul_assoc, I_mul_I]; simp
  have hz : exp ((b : ℂ) * z) = (Real.exp (b * z) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  simp only [wave, hi, mul_zero]
  rw [Complex.exp_add, hz, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_comm]
  simp

private lemma origin_bound (ν : ℝ) (a : ℂ) (t : ℝ) : |wave ν 0 a t 0| ≤ ‖a‖ := by
  apply (Complex.abs_re_le_norm _).trans
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma nonzero_at_origin {ν : ℝ} (hω : 0 < ν) {a : ℂ} (ha : a ≠ 0) :
    ∃ t, wave ν 0 a t 0 ≠ 0 := by
  by_contra! h
  apply ha
  apply (wave_eq_iff hω 0 a 0).mp
  intro t z
  simpa [wave] using h t

private lemma large_wave {ν b : ℝ} (hω : 0 < ν) (hb : b ≠ 0) {a : ℂ} (ha : a ≠ 0) (M : ℝ) :
    ∃ t z, 0 < b * z ∧ M < |wave ν (I * b) a t z| := by
  obtain ⟨t, ht⟩ := nonzero_at_origin hω ha
  let u := |wave ν 0 a t 0|
  have hu : 0 < u := abs_pos.mpr ht
  let L := |M| / u + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) hu.le) zero_lt_one
  have hz : b * (L / b) = L := by field_simp
  refine ⟨t, L / b, by rwa [hz], ?_⟩
  rw [imaginary_wave, abs_mul, abs_of_pos (Real.exp_pos _), hz]
  change M < Real.exp L * u
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp L) hu.le
  have hquot : |M| / u * u = |M| := div_mul_cancel₀ _ hu.ne'
  dsimp [L] at hexp
  nlinarith [le_abs_self M]

/-- For positive frequency, nonzero complex component amplitude `a`, and nonzero real `b`, the
real wave at `k = i b` is unbounded on all depths and times. Its absolute value is uniformly
bounded on `z > 0` exactly when `b < 0`: of the two roots below cutoff only `-iκ` is bounded.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; half-space and whole-space bounds
for the stated phase convention derived here. -/
theorem bounded_evanescent_branch {ν b : ℝ} (hω : 0 < ν) (hb : b ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    (¬ ∃ M : ℝ, ∀ t z, |wave ν (I * b) a t z| ≤ M) ∧
    ((∃ M : ℝ, ∀ t z, 0 < z → |wave ν (I * b) a t z| ≤ M) ↔ b < 0) := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨t, z, _, h⟩ := large_wave hω hb ha M
    exact (hM t z).not_gt h
  · constructor
    · rintro ⟨M, hM⟩
      by_contra! h
      obtain ⟨t, z, hz, hgt⟩ := large_wave hω hb ha M
      have hz' : 0 < z := pos_of_mul_pos_right hz h
      exact (hM t z hz').not_gt hgt
    · intro h
      refine ⟨‖a‖, fun t z hz => ?_⟩
      rw [imaginary_wave, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (b * z) * |wave ν 0 a t 0| ≤ 1 * |wave ν 0 a t 0| := by
             gcongr
             exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h.le hz.le)
           _ ≤ ‖a‖ := by simpa using origin_bound ν a t

/-! ## D. Phase and group velocities -/

/-- For positive gas parameters and vacuum speed `c`, let `k ≠ 0` be a real wavenumber and
`ω > 0` satisfy `c²k² = ω²-ωₚ²`. Then `ω = √(ωₚ²+c²k²)`, the derivative of that branch is
`c²k/ω`, and `|ω/k| > c > |c²k/ω|`. Both signed velocities have positive product with `k`, so
both point in its direction. This excludes the cutoff, where the phase speed is undefined.
Sources: Feynman, Leighton and Sands, Vol. II, §§32-6–7; differentiated positive-frequency
branch, strict comparisons and both propagation directions derived here. -/
theorem propagating_velocities (G : Gas) (c : SpeedOfLight) {ν k : ℝ} (hω : 0 < ν) (hk : k ≠ 0)
    (hd : c.val ^ 2 * k ^ 2 = ν ^ 2 - G.slab.ω ^ 2) :
    Real.sqrt (G.slab.ω ^ 2 + c.val ^ 2 * k ^ 2) = ν ∧
    HasDerivAt (fun l : ℝ => Real.sqrt (G.slab.ω ^ 2 + c.val ^ 2 * l ^ 2))
      (c.val ^ 2 * k / ν) k ∧ c.val < |ν / k| ∧ |c.val ^ 2 * k / ν| < c.val ∧
    0 < (ν / k) * k ∧ 0 < (c.val ^ 2 * k / ν) * k := by
  have hrad : G.slab.ω ^ 2 + c.val ^ 2 * k ^ 2 = ν ^ 2 := by linarith
  have hs : Real.sqrt (G.slab.ω ^ 2 + c.val ^ 2 * k ^ 2) = ν := by
    rw [hrad, Real.sqrt_sq hω.le]
  have hk' : HasDerivAt (fun l : ℝ => l ^ 2) (2 * k) k := by
    simpa using hasDerivAt_pow 2 k
  have hd' := (hk'.const_mul (c.val ^ 2)).const_add (G.slab.ω ^ 2)
  have hs' := hd'.sqrt (by rw [hrad]; positivity)
  have hlt : c.val * |k| < ν := by
    have hsq : (c.val * k) ^ 2 < ν ^ 2 := by nlinarith [sq_pos_of_pos G.slab.ω_pos]
    simpa [abs_mul, abs_of_pos c.pos, abs_of_pos hω] using sq_lt_sq.mp hsq
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
  · have hval : c.val ^ 2 * (2 * k) / (2 * Real.sqrt (G.slab.ω ^ 2 + c.val ^ 2 * k ^ 2)) =
        c.val ^ 2 * k / ν := by rw [hs]; ring
    exact hval ▸ hs'
  · rw [abs_div, abs_of_pos hω, lt_div_iff₀ (abs_pos.mpr hk)]
    exact hlt
  · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hω, div_lt_iff₀ hω]
    nlinarith [mul_lt_mul_of_pos_left hlt c.pos]
  · rwa [div_mul_cancel₀ _ hk]
  · have hpos := div_pos (mul_pos (sq_pos_of_pos c.pos) (sq_pos_of_ne_zero hk)) hω
    convert hpos using 1
    ring

end PhyslibExt.Electromagnetism.FreeElectronPlasma
