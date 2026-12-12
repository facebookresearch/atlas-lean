/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria of the mixed-order Caputo–Fabrizio SIS model

The mixed-order SIS model of Balzotti, D'Ovidio, Lai and Loreti uses a
Caputo–Fabrizio derivative for the susceptible population and an ordinary
derivative for the infected population.  After differentiating the fractional
equation, the resulting first-order system has the conserved quantity

`M S + α I + (1 - α) (β - γ - β I / (S + I)) I`.

This module formalizes the algebraic equilibrium calculation for that reduced
first-order system.  On a positive conserved level `P`, the nonnegative
stationary states are the disease-free state `(P / M, 0)` and, when `γ < β`,
the endemic state

`(γ P / (α (β - γ) + M γ), (β - γ) P / (α (β - γ) + M γ))`.

The disease-free susceptible coordinate `P / M` is derived here from the
conservation law.  Proposition 1 of the source prints `P` for its subcritical
susceptible limit, which agrees only when `M = 1`.

## Reference

C. Balzotti, M. D'Ovidio, A. C. Lai and P. Loreti, "Effects of Fractional
Derivatives with Different Orders in SIS Epidemic Models", Computation 9
(2021), 89, Section 3.1, https://doi.org/10.3390/computation9080089.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CaputoFabrizioSIS

/-- The first integral of the reduced first-order Caputo–Fabrizio SIS system.
The value at the initial state is the source's `Pα`. -/
noncomputable def conservedQuantity (α M β γ S I : ℝ) : ℝ :=
  M * S + α * I + (1 - α) * (β - γ - β * I / (S + I)) * I

/-- The infected component of the reduced first-order SIS vector field. -/
noncomputable def infectedField (β γ S I : ℝ) : ℝ :=
  (β * S / (S + I) - γ) * I

/-- The common denominator in the endemic equilibrium. -/
def equilibriumDenominator (α M β γ : ℝ) : ℝ :=
  α * (β - γ) + M * γ

/-- The infected coordinate of the endemic equilibrium. -/
noncomputable def endemicInfected (α M β γ P : ℝ) : ℝ :=
  (β - γ) * P / equilibriumDenominator α M β γ

/-- The susceptible coordinate of the endemic equilibrium. -/
noncomputable def endemicSusceptible (α M β γ P : ℝ) : ℝ :=
  γ * P / equilibriumDenominator α M β γ

/-- Under the parameter assumptions of the model, the endemic denominator is positive. -/
theorem equilibriumDenominator_pos {α M β γ : ℝ} (hα : 0 ≤ α) (hMα : α ≤ M)
    (hM : 0 < M) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < equilibriumDenominator α M β γ := by
  rw [equilibriumDenominator]
  have hrewrite : α * (β - γ) + M * γ = α * β + (M - α) * γ := by ring
  rw [hrewrite]
  rcases hα.eq_or_lt with rfl | hαpos
  · simpa using mul_pos hM hγ
  · exact add_pos_of_pos_of_nonneg (mul_pos hαpos hβ)
      (mul_nonneg (sub_nonneg.mpr hMα) hγ.le)

/-- The disease-free state has conserved quantity `P` and zero infected vector field.
Its susceptible coordinate `P / M` follows from the conservation law at `I = 0`; this is
derived here, correcting the source's printed subcritical limit `P`. -/
theorem diseaseFree_equilibrium {α M β γ P : ℝ} (hM : M ≠ 0) :
    conservedQuantity α M β γ (P / M) 0 = P ∧
      infectedField β γ (P / M) 0 = 0 := by
  constructor
  · simp only [conservedQuantity, mul_zero, zero_div, sub_zero, add_zero]
    field_simp
  · simp [infectedField]

/-- The endemic infected coordinate is positive exactly above the threshold `γ < β`. -/
theorem endemicInfected_pos_iff {α M β γ P : ℝ} (hα : 0 ≤ α) (hMα : α ≤ M)
    (hM : 0 < M) (hβ : 0 < β) (hγ : 0 < γ) (hP : 0 < P) :
    0 < endemicInfected α M β γ P ↔ γ < β := by
  have hD := equilibriumDenominator_pos hα hMα hM hβ hγ
  constructor
  · intro h
    have hnum : 0 < (β - γ) * P := by
      have hmul := mul_pos h hD
      rw [endemicInfected, div_mul_cancel₀ _ hD.ne'] at hmul
      exact hmul
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hP).mp hnum)
  · intro h
    exact div_pos (mul_pos (sub_pos.mpr h) hP) hD

/-- Above the threshold, the stated endemic coordinates have conserved quantity `P` and
zero infected vector field; both coordinates are strictly positive.

This is the endemic-equilibrium calculation in Proposition 1 of Balzotti et al. -/
theorem endemic_equilibrium {α M β γ P : ℝ} (hα : 0 ≤ α) (hMα : α ≤ M)
    (hM : 0 < M) (hβ : 0 < β) (hγ : 0 < γ) (hP : 0 < P) (hγβ : γ < β) :
    0 < endemicSusceptible α M β γ P ∧
      0 < endemicInfected α M β γ P ∧
      conservedQuantity α M β γ (endemicSusceptible α M β γ P)
          (endemicInfected α M β γ P) = P ∧
      infectedField β γ (endemicSusceptible α M β γ P)
          (endemicInfected α M β γ P) = 0 := by
  have hD := equilibriumDenominator_pos hα hMα hM hβ hγ
  have hI : 0 < endemicInfected α M β γ P :=
    (endemicInfected_pos_iff hα hMα hM hβ hγ hP).2 hγβ
  have hS : 0 < endemicSusceptible α M β γ P :=
    div_pos (mul_pos hγ hP) hD
  have hsum : endemicSusceptible α M β γ P + endemicInfected α M β γ P =
      β * P / equilibriumDenominator α M β γ := by
    simp only [endemicSusceptible, endemicInfected]
    ring
  have hsum_pos : 0 < endemicSusceptible α M β γ P + endemicInfected α M β γ P :=
    add_pos hS hI
  have hratio : β * endemicSusceptible α M β γ P /
      (endemicSusceptible α M β γ P + endemicInfected α M β γ P) = γ := by
    rw [hsum, endemicSusceptible]
    field_simp [hD.ne', hβ.ne', hP.ne']
  refine ⟨hS, hI, ?_, ?_⟩
  · rw [conservedQuantity]
    have hzero : β - γ - β * endemicInfected α M β γ P /
        (endemicSusceptible α M β γ P + endemicInfected α M β γ P) = 0 := by
      have hratio' : β * endemicSusceptible α M β γ P =
          γ * (endemicSusceptible α M β γ P + endemicInfected α M β γ P) :=
        (div_eq_iff hsum_pos.ne').mp hratio
      rw [sub_eq_zero, eq_div_iff hsum_pos.ne']
      linear_combination hratio'
    rw [hzero]
    simp only [mul_zero, zero_mul, add_zero]
    simp only [endemicSusceptible, endemicInfected, equilibriumDenominator]
    field_simp [hD.ne']
    ring
  · simp [infectedField, hratio]

/-- **Equilibrium classification for the reduced Caputo–Fabrizio SIS system.**
On a positive conserved level `P`, a nonnegative state with positive total population has
zero infected vector field iff it is the disease-free state, or `γ < β` and it is the
endemic state from Proposition 1 of Balzotti et al.

The statement concerns the differentiated first-order system.  The original fractional
equation additionally imposes its compatibility condition at `t = 0`. -/
theorem infectedField_eq_zero_iff {α M β γ P S I : ℝ} (hα : 0 ≤ α) (hMα : α ≤ M)
    (hM : 0 < M) (hβ : 0 < β) (hγ : 0 < γ) (hP : 0 < P)
    (hS : 0 ≤ S) (hI : 0 ≤ I) (htotal : 0 < S + I)
    (hconserved : conservedQuantity α M β γ S I = P) :
    infectedField β γ S I = 0 ↔
      (S = P / M ∧ I = 0) ∨
      (γ < β ∧ S = endemicSusceptible α M β γ P ∧
        I = endemicInfected α M β γ P) := by
  constructor
  · intro hfield
    rw [infectedField] at hfield
    rcases eq_or_ne I 0 with hIzero | hIne
    · subst I
      have hMS : M * S = P := by simpa [conservedQuantity] using hconserved
      have hSM : S * M = P := by simpa [mul_comm] using hMS
      exact Or.inl ⟨(eq_div_iff hM.ne').2 hSM, rfl⟩
    · have hrate : β * S / (S + I) - γ = 0 :=
        (mul_eq_zero.mp hfield).resolve_right hIne
      have hIpos : 0 < I := lt_of_le_of_ne hI (Ne.symm hIne)
      have hratio : β * S / (S + I) = γ := sub_eq_zero.mp hrate
      have hratio' : β * S = γ * (S + I) := (div_eq_iff htotal.ne').mp hratio
      have hlinear : (β - γ) * S = γ * I := by
        linear_combination hratio'
      have hγβ : γ < β := by
        by_contra hnot
        have h : β ≤ γ := le_of_not_gt hnot
        have hleft : (β - γ) * S ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hS
        have hright : 0 < γ * I := mul_pos hγ hIpos
        rw [hlinear] at hleft
        linarith
      have hzero : β - γ - β * I / (S + I) = 0 := by
        rw [sub_eq_zero, eq_div_iff htotal.ne']
        linear_combination hratio'
      have hconserved' : M * S + α * I = P := by
        rw [conservedQuantity, hzero] at hconserved
        simpa only [mul_zero, zero_mul, add_zero] using hconserved
      have hD := equilibriumDenominator_pos hα hMα hM hβ hγ
      have hIeq : I = endemicInfected α M β γ P := by
        rw [endemicInfected]
        apply (eq_div_iff hD.ne').2
        rw [equilibriumDenominator]
        linear_combination (β - γ) * hconserved' - M * hlinear
      have hSeq : S = endemicSusceptible α M β γ P := by
        rw [endemicSusceptible]
        apply (eq_div_iff hD.ne').2
        rw [equilibriumDenominator]
        linear_combination γ * hconserved' + α * hlinear
      exact Or.inr ⟨hγβ, hSeq, hIeq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hγβ, rfl, rfl⟩)
    · simp [infectedField]
    · exact (endemic_equilibrium hα hMα hM hβ hγ hP hγβ).2.2.2

end Domains.Biology.Epidemiology.CaputoFabrizioSIS
