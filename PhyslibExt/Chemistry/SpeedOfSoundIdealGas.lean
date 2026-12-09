/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import PhyslibExt.Chemistry.Thermodynamics.FirstLaw

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Speed of sound in an ideal gas

`PhyslibExt.Physics.speedOfSound_idealGas` proves the sound-speed identities,
adiabatic and isothermal wave equations, travelling-wave impedance and its
normalisations, and two impedance counterexamples for the linearised gas system.

## Main results

- `PhyslibExt.Physics.speedOfSound_idealGas`.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition (Basic Books, 2010), Sections 47-3–47-5,
https://www.feynmanlectures.caltech.edu/I_47.html.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Physics

private lemma dt (f : ℝ → ℝ → ℝ)
    (hf : Differentiable ℝ (fun q : ℝ × ℝ => f q.1 q.2)) (t x : ℝ) :
    deriv (fun s => f s x) t =
      fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (t, x) (1, 0) := by
  simpa only [Function.comp_def, id] using ((hf (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
private lemma dx (f : ℝ → ℝ → ℝ)
    (hf : Differentiable ℝ (fun q : ℝ × ℝ => f q.1 q.2)) (t x : ℝ) :
    deriv (fun y => f t y) x =
      fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (t, x) (0, 1) := by
  simpa only [Function.comp_def, id] using ((hf (t, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
private lemma mixed (f : ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2)) (t x : ℝ) :
    deriv (fun s => deriv (fun y => f s y) x) t =
      deriv (fun y => deriv (fun s => f s y) t) x := by
  have hd := hf.differentiable (by norm_num)
  have hdd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h₁ := ((hdd (t, x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (t, x))).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h₂ := ((hdd (t, x)).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (t, x))).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  simp only [Function.comp_def, id] at h₁ h₂
  simp_rw [dx f hd, dt f hd]
  rw [h₁.deriv, h₂.deriv]
  simpa using (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
private lemma wave (a b : ℝ) (hb : b ≠ 0) (r p u : ℝ → ℝ → ℝ)
    (hr : ContDiff ℝ 2 (fun q : ℝ × ℝ => r q.1 q.2))
    (hp : ContDiff ℝ 2 (fun q : ℝ × ℝ => p q.1 q.2))
    (hu : ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2))
    (hc : ∀ t x, deriv (fun s => r s x) t + b * deriv (fun y => u t y) x = 0)
    (hm : ∀ t x, b * deriv (fun s => u s x) t = -deriv (fun y => p t y) x)
    (ha : ∀ t x, p t x = a * r t x) :
    ∀ f : ℝ → ℝ → ℝ, (f = r ∨ f = p ∨ f = u) → ∀ t x,
      deriv (deriv (fun s => f s x)) t = a * deriv (deriv (fun y => f t y)) x := by
  have hct (t x : ℝ) : deriv (fun s => r s x) t = -b * deriv (fun y => u t y) x := by
    linarith [hc t x]
  have hmt (t x : ℝ) : deriv (fun s => u s x) t = -b⁻¹ * deriv (fun y => p t y) x := by
    have h := hm t x
    field_simp
    nlinarith
  have hrt (t x : ℝ) : deriv (deriv (fun s => r s x)) t =
      a * deriv (deriv (fun y => r t y)) x := by
    change deriv (fun s => deriv (fun z => r z x) s) t = _
    calc
      _ = -b * deriv (fun s => deriv (fun y => u s y) x) t := by
        simp_rw [hct, deriv_const_mul_field]
      _ = -b * deriv (fun y => deriv (fun s => u s y) t) x := by rw [mixed u hu]
      _ = -b * (-b⁻¹ * deriv (deriv (fun y => p t y)) x) := by
        simp_rw [hmt, deriv_const_mul_field]
      _ = a * deriv (deriv (fun y => r t y)) x := by
        simp_rw [ha, deriv_const_mul_field']
        simp [hb]
  have hut (t x : ℝ) : deriv (deriv (fun s => u s x)) t =
      a * deriv (deriv (fun y => u t y)) x := by
    change deriv (fun s => deriv (fun z => u z x) s) t = _
    calc
      _ = -b⁻¹ * deriv (fun s => deriv (fun y => p s y) x) t := by
        simp_rw [hmt, deriv_const_mul_field]
      _ = -b⁻¹ * deriv (fun y => deriv (fun s => p s y) t) x := by rw [mixed p hp]
      _ = -b⁻¹ * (a * (-b * deriv (deriv (fun y => u t y)) x)) := by
        simp_rw [ha, deriv_const_mul_field, hct]
        simp only [deriv_const_mul_field]
      _ = a * deriv (deriv (fun y => u t y)) x := by field_simp
  intro f hf t x
  rcases hf with rfl | rfl | rfl
  · exact hrt t x
  · simp_rw [ha, deriv_const_mul_field']
    rw [hrt]
  · exact hut t x
private lemma travel (b c : ℝ) (P U : ℝ → ℝ)
    (hP : ContDiff ℝ 1 P) (hU : ContDiff ℝ 1 U)
    (hm : ∀ t x : ℝ, b * deriv (fun s => U (x - c * s)) t =
      -deriv (fun y => P (y - c * t)) x) :
    ∃ k : ℝ, ∀ ξ : ℝ, P ξ - b * c * U ξ = k := by
  have hpd := hP.differentiable one_ne_zero
  have hud := hU.differentiable one_ne_zero
  have hdu (ξ : ℝ) : deriv (fun s => U (ξ - c * s)) 0 = deriv U ξ * (-c) := by
    have hin : HasDerivAt (fun s : ℝ => ξ - c * s) (-c) 0 := by
      simpa [id] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub ξ
    have hout : HasDerivAt U (deriv U ξ) (ξ - c * (0 : ℝ)) := by
      simpa only [mul_zero, sub_zero] using (hud ξ).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => U (ξ - c * s)) (deriv U ξ * (-c)) 0 := by
      simpa only [Function.comp_def] using hout.comp (𝕜 := ℝ) (𝕜' := ℝ) 0 hin
    exact hcomp.deriv
  have hd (ξ : ℝ) : HasDerivAt (fun z => P z - b * c * U z) 0 ξ := by
    have h := hm 0 ξ
    simp only [mul_zero, sub_zero, hdu] at h
    convert (hpd ξ).hasDerivAt.sub ((hud ξ).hasDerivAt.const_mul (b * c)) using 1
    nlinarith
  refine ⟨P 0 - b * c * U 0, fun ξ => ?_⟩
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) ξ 0
private lemma both (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (ha : c ^ 2 = a) :
    ∃ P Q : ℝ → ℝ, ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      (∃ ξ η : ℝ, P ξ ≠ P η) ∧ (∃ ξ η : ℝ, Q ξ ≠ Q η) ∧
      let p : ℝ → ℝ → ℝ := fun t x => P (x - c * t) + Q (x + c * t)
      let r : ℝ → ℝ → ℝ := fun t x => p t x / c ^ 2
      let u : ℝ → ℝ → ℝ := fun t x => (P (x - c * t) - Q (x + c * t)) / (b * c)
      (ContDiff ℝ 2 (fun q : ℝ × ℝ => r q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => p q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2)) ∧
      (∀ t x : ℝ, deriv (fun s => r s x) t + b * deriv (fun y => u t y) x = 0) ∧
      (∀ t x : ℝ, b * deriv (fun s => u s x) t = -deriv (fun y => p t y) x) ∧
      (∀ t x : ℝ, p t x = a * r t x) ∧
      (∃ t x : ℝ, p t x ≠ b * c * u t x) := by
  refine ⟨id, id, contDiff_id, contDiff_id, ⟨0, 1, by norm_num⟩,
    ⟨0, 1, by norm_num⟩, ?_⟩
  dsimp only [id]
  have hp (t x : ℝ) : (x - c * t) + (x + c * t) = 2 * x := by ring
  have hu (t x : ℝ) : ((x - c * t) - (x + c * t)) / (b * c) = -2 * t / b := by
    field_simp
    ring
  simp_rw [hp, hu]
  refine ⟨⟨by fun_prop, by fun_prop, by fun_prop⟩, ?_, ?_, ?_, ?_⟩
  · intro t x
    simp
  · intro t x
    simp only [deriv_div_const, deriv_const_mul_id]
    field_simp
  · intro t x
    rw [← ha]
    field_simp
  · exact ⟨0, 1, by norm_num⟩


/-- Small adiabatic disturbances of a uniform ideal gas at rest satisfy the one-dimensional
wave equation with positive speed `c = √(γ p₀ / ρ₀) = √(γ R T₀ / M)`, where the constant
`γ = Cp / Cv > 1` and `M` is the molar mass. The gas is inviscid and non-conducting.
The hypotheses are the first-order continuity, momentum and adiabatic pressure-density
equations for `ρ = ρ₀ + ρ₁`, `p = p₀ + p₁` and velocity `u`; time is the first argument.
The adiabatic closure comes from `p ρ ^ (-γ)` being constant, equivalently the pressure-volume
invariant `Chemistry.Thermodynamics.adiabatic_invariant_pV` with `V ∝ 1 / ρ`.
The background equation of state uses one mole in volume `M / ρ₀`.
Positive `R`, absolute temperature `T₀`, molar mass and `Cv` specify the physical domain.

When all three fields are jointly C², each satisfies `f_tt = c² f_xx`.
For C¹ profiles `p₁(t,x) = P(x-ct)` and `u(t,x) = U(x-ct)`, the difference
`p₁ - ρ₀ c u` is constant. Equality `P = ρ₀ c U` at any one point makes this constant zero.
Vanishing ahead is expressed by both profiles tending to zero at +∞; in particular this
includes profiles that are identically zero beyond a wave front. A nonzero constant pressure
offset is a right-travelling solution that violates the impedance equality. A superposition
of nonconstant waves travelling in both directions can also violate it; both failures are
requested below as jointly C² solutions of the linearised system.
At fixed temperature the speed is independent of background pressure. Jointly C² solutions
of the same continuity and momentum equations with the isothermal closure
`p₁' = (p₀ / ρ₀) ρ₁'` satisfy the wave equation with the smaller speed `√(p₀ / ρ₀)`.

The source derives the displacement wave equation and the ideal-gas sound speed. It does not
prove the three-field adiabatic and isothermal implications in this form, the pressure–velocity
offset and its normalisations, or the two impedance counterexamples requested here.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, New Millennium Edition (Basic Books, 2010), Sections 47-3–47-5,
https://www.feynmanlectures.caltech.edu/I_47.html. -/
public theorem speedOfSound_idealGas
    (Cp Cv R T₀ M p₀ ρ₀ : ℝ)
    (hCv : 0 < Cv) (hR : 0 < R) (hT₀ : 0 < T₀) (hM : 0 < M)
    (hp₀ : 0 < p₀) (hρ₀ : 0 < ρ₀)
    (hγ : 1 < Chemistry.Thermodynamics.heatCapacityRatio Cp Cv)
    (hEOS : p₀ = Chemistry.Thermodynamics.idealGasP 1 R T₀ (M / ρ₀))
    (ρ₁ p₁ u : ℝ → ℝ → ℝ)
    (hContinuity : ∀ t x : ℝ,
      deriv (fun s => ρ₁ s x) t + ρ₀ * deriv (fun y => u t y) x = 0)
    (hMomentum : ∀ t x : ℝ,
      ρ₀ * deriv (fun s => u s x) t = -deriv (fun y => p₁ t y) x)
    (hAdiabatic : ∀ t x : ℝ,
      p₁ t x = (Chemistry.Thermodynamics.heatCapacityRatio Cp Cv * p₀ / ρ₀) * ρ₁ t x) :
    let γ := Chemistry.Thermodynamics.heatCapacityRatio Cp Cv
    let c := Real.sqrt (γ * p₀ / ρ₀)
    (0 < c ∧ c = Real.sqrt (γ * R * T₀ / M) ∧
      c ^ 2 = γ * p₀ / ρ₀ ∧ c ^ 2 = γ * R * T₀ / M ∧
      p₀ = ρ₀ * R * T₀ / M) ∧
    ((ContDiff ℝ 2 (fun q : ℝ × ℝ => ρ₁ q.1 q.2) ∧
      ContDiff ℝ 2 (fun q : ℝ × ℝ => p₁ q.1 q.2) ∧
      ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2)) →
      ∀ f : ℝ → ℝ → ℝ, (f = ρ₁ ∨ f = p₁ ∨ f = u) → ∀ t x : ℝ,
        deriv (deriv (fun s => f s x)) t =
          c ^ 2 * deriv (deriv (fun y => f t y)) x) ∧
    (∀ P U : ℝ → ℝ, ContDiff ℝ 1 P → ContDiff ℝ 1 U →
      (∀ t x : ℝ, p₁ t x = P (x - c * t)) →
      (∀ t x : ℝ, u t x = U (x - c * t)) →
      (∃ k : ℝ, (∀ ξ : ℝ, P ξ - ρ₀ * c * U ξ = k) ∧
        ∀ t x : ℝ, p₁ t x - ρ₀ * c * u t x = k) ∧
      ((∃ ξ₀ : ℝ, P ξ₀ = ρ₀ * c * U ξ₀) →
        ∀ t x : ℝ, p₁ t x = ρ₀ * c * u t x) ∧
      (Tendsto P atTop (𝓝 0) → Tendsto U atTop (𝓝 0) →
        ∀ t x : ℝ, p₁ t x = ρ₀ * c * u t x)) ∧
    (∀ p₂ ρ₂ : ℝ, 0 < p₂ → 0 < ρ₂ →
      p₂ = Chemistry.Thermodynamics.idealGasP 1 R T₀ (M / ρ₂) →
      Real.sqrt (γ * p₂ / ρ₂) = c) ∧
    (0 < Real.sqrt (p₀ / ρ₀) ∧
      Real.sqrt (p₀ / ρ₀) = Real.sqrt (R * T₀ / M) ∧
      Real.sqrt (p₀ / ρ₀) < c) ∧
    (∀ (ρ₁' p₁' u' : ℝ → ℝ → ℝ)
      (hIsoDensity : ContDiff ℝ 2 (fun q : ℝ × ℝ => ρ₁' q.1 q.2))
      (hIsoPressure : ContDiff ℝ 2 (fun q : ℝ × ℝ => p₁' q.1 q.2))
      (hIsoVelocity : ContDiff ℝ 2 (fun q : ℝ × ℝ => u' q.1 q.2))
      (hIsoContinuity : ∀ t x : ℝ,
        deriv (fun s => ρ₁' s x) t + ρ₀ * deriv (fun y => u' t y) x = 0)
      (hIsoMomentum : ∀ t x : ℝ,
        ρ₀ * deriv (fun s => u' s x) t = -deriv (fun y => p₁' t y) x)
      (hIsothermal : ∀ t x : ℝ, p₁' t x = (p₀ / ρ₀) * ρ₁' t x),
      ∀ f : ℝ → ℝ → ℝ, (f = ρ₁' ∨ f = p₁' ∨ f = u') → ∀ t x : ℝ,
        deriv (deriv (fun s => f s x)) t =
          Real.sqrt (p₀ / ρ₀) ^ 2 * deriv (deriv (fun y => f t y)) x) ∧
    (∃ a : ℝ, a ≠ 0 ∧
      let ρOff : ℝ → ℝ → ℝ := fun _ _ => a / c ^ 2
      let pOff : ℝ → ℝ → ℝ := fun _ _ => a
      let uOff : ℝ → ℝ → ℝ := fun _ _ => 0
      (ContDiff ℝ 2 (fun q : ℝ × ℝ => ρOff q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => pOff q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => uOff q.1 q.2)) ∧
      (∀ t x : ℝ,
        deriv (fun s => ρOff s x) t + ρ₀ * deriv (fun y => uOff t y) x = 0) ∧
      (∀ t x : ℝ,
        ρ₀ * deriv (fun s => uOff s x) t = -deriv (fun y => pOff t y) x) ∧
      (∀ t x : ℝ, pOff t x = (γ * p₀ / ρ₀) * ρOff t x) ∧
      (∃ P U : ℝ → ℝ, ContDiff ℝ 1 P ∧ ContDiff ℝ 1 U ∧
        (∀ ξ : ℝ, P ξ = a) ∧ (∀ ξ : ℝ, U ξ = 0) ∧
        (∀ t x : ℝ, pOff t x = P (x - c * t)) ∧
        (∀ t x : ℝ, uOff t x = U (x - c * t))) ∧
      (∀ t x : ℝ, pOff t x ≠ ρ₀ * c * uOff t x)) ∧
    (∃ P Q : ℝ → ℝ, ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      (∃ ξ η : ℝ, P ξ ≠ P η) ∧ (∃ ξ η : ℝ, Q ξ ≠ Q η) ∧
      let pBoth : ℝ → ℝ → ℝ := fun t x => P (x - c * t) + Q (x + c * t)
      let ρBoth : ℝ → ℝ → ℝ := fun t x => pBoth t x / c ^ 2
      let uBoth : ℝ → ℝ → ℝ := fun t x =>
        (P (x - c * t) - Q (x + c * t)) / (ρ₀ * c)
      (ContDiff ℝ 2 (fun q : ℝ × ℝ => ρBoth q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => pBoth q.1 q.2) ∧
        ContDiff ℝ 2 (fun q : ℝ × ℝ => uBoth q.1 q.2)) ∧
      (∀ t x : ℝ,
        deriv (fun s => ρBoth s x) t + ρ₀ * deriv (fun y => uBoth t y) x = 0) ∧
      (∀ t x : ℝ,
        ρ₀ * deriv (fun s => uBoth s x) t = -deriv (fun y => pBoth t y) x) ∧
      (∀ t x : ℝ, pBoth t x = (γ * p₀ / ρ₀) * ρBoth t x) ∧
      (∃ t x : ℝ, pBoth t x ≠ ρ₀ * c * uBoth t x))
    := by
  have _hCv := hCv
  dsimp only
  let γ := Chemistry.Thermodynamics.heatCapacityRatio Cp Cv
  let c := Real.sqrt (γ * p₀ / ρ₀)
  have hg : 0 < γ := lt_trans zero_lt_one hγ
  have hb : ρ₀ ≠ 0 := ne_of_gt hρ₀
  have hm : M ≠ 0 := ne_of_gt hM
  have ha : 0 < γ * p₀ / ρ₀ := div_pos (mul_pos hg hp₀) hρ₀
  have hc : 0 < c := Real.sqrt_pos.2 ha
  have hcn : c ≠ 0 := ne_of_gt hc
  have hs : c ^ 2 = γ * p₀ / ρ₀ := Real.sq_sqrt (le_of_lt ha)
  have he : p₀ = ρ₀ * R * T₀ / M := by
    rw [hEOS, Chemistry.Thermodynamics.idealGasP]
    field_simp
  have hratio : p₀ / ρ₀ = R * T₀ / M := by rw [he]; field_simp
  have hcoef : γ * p₀ / ρ₀ = γ * R * T₀ / M := by rw [he]; field_simp
  have hi : 0 < p₀ / ρ₀ := div_pos hp₀ hρ₀
  refine ⟨⟨hc, congrArg Real.sqrt hcoef, hs, hs.trans hcoef, he⟩, ?_, ?_, ?_,
    ⟨Real.sqrt_pos.2 hi, congrArg Real.sqrt hratio, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨hr, hp, hu⟩
    rw [hs]
    exact wave (γ * p₀ / ρ₀) ρ₀ hb ρ₁ p₁ u hr hp hu hContinuity hMomentum hAdiabatic
  · intro P U hP hU hp hu
    have ht : ∀ t x : ℝ, ρ₀ * deriv (fun s => U (x - c * s)) t =
        -deriv (fun y => P (y - c * t)) x := by
      intro t x
      simpa only [hp, hu] using hMomentum t x
    obtain ⟨k, hk⟩ := travel ρ₀ c P U hP hU ht
    have hfield (t x : ℝ) : p₁ t x - ρ₀ * c * u t x = k := by rw [hp, hu]; exact hk _
    refine ⟨⟨k, hk, hfield⟩, ?_, ?_⟩
    · rintro ⟨ξ, hξ⟩ t x
      have hz : k = 0 := by linarith [hk ξ]
      linarith [hfield t x]
    · intro hPlim hUlim t x
      have hlim : Tendsto (fun ξ => P ξ - ρ₀ * c * U ξ) atTop (𝓝 0) := by
        simpa using hPlim.sub (hUlim.const_mul (ρ₀ * c))
      have hz : k = 0 := tendsto_const_nhds_iff.1 (by simpa only [hk] using hlim)
      linarith [hfield t x]
  · intro p₂ ρ₂ hp₂ hρ₂ he₂
    have hn₂ : ρ₂ ≠ 0 := ne_of_gt hρ₂
    have he₂' : p₂ = ρ₂ * R * T₀ / M := by
      rw [he₂, Chemistry.Thermodynamics.idealGasP]
      field_simp
    apply congrArg Real.sqrt
    rw [he₂', he]
    field_simp
  · apply Real.sqrt_lt_sqrt (le_of_lt hi)
    have h : p₀ < γ * p₀ := by nlinarith
    exact (div_lt_div_iff_of_pos_right hρ₀).2 h
  · intro ρ₁' p₁' u' hIsoDensity hIsoPressure hIsoVelocity hIsoContinuity hIsoMomentum hIsothermal
    rw [Real.sq_sqrt (le_of_lt hi)]
    exact wave (p₀ / ρ₀) ρ₀ hb ρ₁' p₁' u' hIsoDensity hIsoPressure hIsoVelocity
      hIsoContinuity hIsoMomentum hIsothermal
  · refine ⟨1, one_ne_zero, ?_⟩
    refine ⟨⟨contDiff_const, contDiff_const, contDiff_const⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t x
      simp
    · intro t x
      simp
    · intro t x
      change (1 : ℝ) = (γ * p₀ / ρ₀) * (1 / c ^ 2)
      rw [hs]
      field_simp
    · exact ⟨fun _ => 1, fun _ => 0, contDiff_const, contDiff_const,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro t x
      simp
  · exact both (γ * p₀ / ρ₀) ρ₀ c hb hcn hs

end WantedExt.Physics

namespace PhyslibExt.Physics

export WantedExt.Physics (speedOfSound_idealGas)

end PhyslibExt.Physics
