/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ThreeCompartmentEffectSite
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic

/-! Tests for the three-compartment mammillary model with an effect site: the rate matrix of a
concrete parameter set, explicit solutions of the amount equations, the target-controlled
infusion rate of a constant target at equilibrium, and, through the stating theorem, the bolus
exponents for distinct and for equal peripheral exit rates, the equilibration half-time and a
constant plasma target. -/

open Real Set

namespace DomainsTest.Biology.Biophysics.ThreeCompartmentEffectSite

open Domains.Biology.Biophysics.ThreeCompartmentEffectSite
open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation)
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment (effectConc)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_eq_of_ne_zero)

-- Volumes `1, 2, 8`, clearances `Q₂ = 2`, `Q₃ = 4`, `CL = 1`: exit rates `1` and `1 / 2`.
private def pDistinct : Params := ⟨1, 2, 8, 2, 4, 1⟩

-- Volumes `1, 2, 4`, clearances `Q₂ = 2`, `Q₃ = 4`, `CL = 1`: both exit rates are `1`.
private def pEqual : Params := ⟨1, 2, 4, 2, 4, 1⟩

/-- The microconstants of `pDistinct` are `k₁₀ = 1`, `k₁₂ = 2`, `k₁₃ = 4`, `k₂₁ = 1` and
`k₃₁ = 1 / 2`. -/
example : rateMatrix pDistinct = !![-7, 1, 1 / 2; 2, -1, 0; 4, 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rateMatrix, pDistinct]

/-- With no infusion, zero amounts solve the amount equations. -/
example (p : Params) : IsSolution p (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro t _
  refine ⟨?_, ?_, ?_⟩ <;> convert hasDerivWithinAt_const t (Ici 0) (0 : ℝ) using 1 <;> simp

/-- The constant infusion `CL c` keeps the amounts at the equilibrium `(V₁ c, V₂ c, V₃ c)`. -/
example (p : Params) (h₁ : p.V₁ ≠ 0) (h₂ : p.V₂ ≠ 0) (h₃ : p.V₃ ≠ 0) (c : ℝ) :
    IsSolution p (fun _ ↦ p.CL * c) (fun _ ↦ p.V₁ * c) (fun _ ↦ p.V₂ * c)
      (fun _ ↦ p.V₃ * c) := by
  intro t _
  refine ⟨?_, ?_, ?_⟩ <;> convert hasDerivWithinAt_const t (Ici 0) _ using 1 <;> field_simp <;>
    ring

-- At equilibrium, the target-controlled infusion rate of a constant plasma target `c` is the
-- maintenance rate `CL c`.
private theorem tciRate_const_at_equilibrium (p : Params) (h₂ : 0 < p.V₂) (h₃ : 0 < p.V₃)
    (hQ₂ : 0 < p.Q₂) (hQ₃ : 0 < p.Q₃) (c t : ℝ) :
    tciRate p (fun _ ↦ c) (fun _ ↦ 0) (p.V₂ * c) (p.V₃ * c) t = p.CL * c := by
  have e (Q V : ℝ) (hQ : 0 < Q) (hV : 0 < V) :
      relaxation (Q / V) (fun _ ↦ Q * c) (V * c) t = V * c := by
    have h := amount_eq_of_ne_zero (k := Q / V) (by positivity) (Q * c) (V * c) t
    rw [amount] at h
    rw [h]
    field_simp
    ring
  simp only [tciRate]
  rw [e _ _ hQ₂ h₂, e _ _ hQ₃ h₃]
  field_simp
  ring

/-- At equilibrium, the target-controlled infusion rate of a constant plasma target `c` is the
maintenance rate `CL c`. -/
example (p : Params) (h₂ : 0 < p.V₂) (h₃ : 0 < p.V₃) (hQ₂ : 0 < p.Q₂) (hQ₃ : 0 < p.Q₃)
    (c t : ℝ) : tciRate p (fun _ ↦ c) (fun _ ↦ 0) (p.V₂ * c) (p.V₃ * c) t = p.CL * c :=
  tciRate_const_at_equilibrium p h₂ h₃ hQ₂ hQ₃ c t

/-- With the distinct exit rates `1` and `1 / 2` of `pDistinct`, the bolus exponents interlace
strictly, `λ₃ < 1 / 2 < λ₂ < 1 < λ₁`, and all three weights are positive. -/
example : ∃ lam₁ lam₂ lam₃ w₁ w₂ w₃ : ℝ, lam₃ < 1 / 2 ∧ 1 / 2 < lam₂ ∧ lam₂ < 1 ∧ 1 < lam₁ ∧
    0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ := by
  obtain ⟨lam₁, lam₂, lam₃, w₁, w₂, w₃, -, -, -, -, -, h1, -, -, h4, -, -, -, -, hne, -, -⟩ :=
    (three_compartment_effect_site (p := pDistinct) (by norm_num [pDistinct])
      (by norm_num [pDistinct]) (by norm_num [pDistinct]) (by norm_num [pDistinct])
      (by norm_num [pDistinct]) (by norm_num [pDistinct]) one_pos).2.2.2.2.2.2.2.2.2.1
  have hk : pDistinct.Q₂ / pDistinct.V₂ = 1 := by norm_num [pDistinct]
  have hk' : pDistinct.Q₃ / pDistinct.V₃ = 1 / 2 := by norm_num [pDistinct]
  obtain ⟨h2, h3, hw1, hw2, hw3⟩ := hne (by rw [hk, hk']; norm_num)
  rw [hk, hk'] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact ⟨lam₁, lam₂, lam₃, w₁, w₂, w₃, by linarith, by linarith, by linarith, by linarith, hw1,
    hw2, hw3⟩

/-- With the equal exit rates of `pEqual`, the middle bolus exponent is the common exit rate `1`
and its weight is `0`, while the other two lie on either side of it. -/
example : ∃ lam₁ lam₂ lam₃ w₂ : ℝ, lam₃ < 1 ∧ lam₂ = 1 ∧ 1 < lam₁ ∧ w₂ = 0 := by
  obtain ⟨lam₁, lam₂, lam₃, -, w₂, -, -, -, -, -, -, h1, -, -, h4, -, -, -, -, -, heq, -⟩ :=
    (three_compartment_effect_site (p := pEqual) (by norm_num [pEqual]) (by norm_num [pEqual])
      (by norm_num [pEqual]) (by norm_num [pEqual]) (by norm_num [pEqual])
      (by norm_num [pEqual]) one_pos).2.2.2.2.2.2.2.2.2.1
  have hk : pEqual.Q₂ / pEqual.V₂ = 1 := by norm_num [pEqual]
  have hk' : pEqual.Q₃ / pEqual.V₃ = 1 := by norm_num [pEqual]
  obtain ⟨h2, hw2⟩ := heq (by rw [hk, hk'])
  rw [hk, hk'] at h1 h4
  rw [hk] at h2
  norm_num at h1 h4
  exact ⟨lam₁, lam₂, lam₃, w₂, h1, h2, h4, hw2⟩

/-- From an empty effect site, a constant plasma concentration `c` is half reached after the
equilibration half-time `log 2 / k_e0`. -/
example (p : Params) (h₁ : 0 < p.V₁) (h₂ : 0 < p.V₂) (h₃ : 0 < p.V₃) (hQ₂ : 0 < p.Q₂)
    (hQ₃ : 0 < p.Q₃) (hCL : 0 < p.CL) {ke0 : ℝ} (hk : 0 < ke0) (c : ℝ) :
    effectConc ke0 0 (fun _ ↦ c) (Real.log 2 / ke0) = c / 2 := by
  have h := (three_compartment_effect_site h₁ h₂ h₃ hQ₂ hQ₃ hCL hk).2.2.2.2.2.2.2.2.2.2.2.1
    c 0 0
  rw [zero_add, (three_compartment_effect_site h₁ h₂ h₃ hQ₂ hQ₃ hCL hk).2.2.2.2.2.2.2.2.2.2.1
    c 0 0] at h
  simp at h
  linarith

/-- The target-controlled infusion of a constant plasma target `c` from the equilibrium amounts
`(V₁ c, V₂ c, V₃ c)` keeps the plasma concentration at `c`. -/
example (p : Params) (h₁ : 0 < p.V₁) (h₂ : 0 < p.V₂) (h₃ : 0 < p.V₃) (hQ₂ : 0 < p.Q₂)
    (hQ₃ : 0 < p.Q₃) (hCL : 0 < p.CL) (c : ℝ) {A₁ A₂ A₃ : ℝ → ℝ}
    (h : IsSolution p (tciRate p (fun _ ↦ c) (fun _ ↦ 0) (p.V₂ * c) (p.V₃ * c)) A₁ A₂ A₃)
    (h0₁ : A₁ 0 = p.V₁ * c) (h0₂ : A₂ 0 = p.V₂ * c) (h0₃ : A₃ 0 = p.V₃ * c) {t : ℝ}
    (ht : 0 ≤ t) : A₁ t / p.V₁ = c :=
  ((three_compartment_effect_site h₁ h₂ h₃ hQ₂ hQ₃ hCL one_pos).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun _ ↦ c) (fun _ ↦ 0) (fun _ _ ↦ hasDerivWithinAt_const _ _ _) continuousOn_const
    (p.V₂ * c) (p.V₃ * c)).2.2.1 A₁ A₂ A₃ h h0₁ h0₂ h0₃ t ht

/-- A nonnegative constant plasma target `c` is followed from the equilibrium peripheral amounts
by an infusion that is continuous and nonnegative, as its rate `CL c` is nonnegative. -/
example (p : Params) (h₁ : 0 < p.V₁) (h₂ : 0 < p.V₂) (h₃ : 0 < p.V₃) (hQ₂ : 0 < p.Q₂)
    (hQ₃ : 0 < p.Q₃) (hCL : 0 < p.CL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ u A₁ A₂ A₃ : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u t) ∧
      IsSolution p u A₁ A₂ A₃ ∧ A₂ 0 = p.V₂ * c ∧ A₃ 0 = p.V₃ * c ∧
      ∀ t, 0 ≤ t → A₁ t / p.V₁ = c :=
  ((three_compartment_effect_site h₁ h₂ h₃ hQ₂ hQ₃ hCL one_pos).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun _ ↦ c) (fun _ ↦ 0) (fun _ _ ↦ hasDerivWithinAt_const _ _ _) continuousOn_const
    (p.V₂ * c) (p.V₃ * c)).2.2.2.2.2 fun t _ ↦ by
      rw [tciRate_const_at_equilibrium p h₂ h₃ hQ₂ hQ₃ c t]
      positivity

end DomainsTest.Biology.Biophysics.ThreeCompartmentEffectSite
