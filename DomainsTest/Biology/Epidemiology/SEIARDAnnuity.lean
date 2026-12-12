/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SEIARDAnnuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the SEIARD annuity identity and level premium

Two concrete instances of `annuity_identity_and_level_premium` with force of interest `1`,
no transmission (`β = 0`) and removal rate `2`:

* Instance A (susceptibles present): `s = 1/2`, `i(t) = e^{-2t} / 2`,
  `r(t) = (1 - e^{-2t}) / 2`, `e = a = d = 0`, with recovery rates `γI = γA = 2` and no
  disease deaths. Both annuities are positive (`Ase = 1/2`, `Aia = 1/6`) and the level
  premium is `1/3`.
* Instance B (everyone initially infected): `s = e = a = 0`, `i(t) = e^{-2t}`,
  `r(t) = d(t) = (1 - e^{-2t}) / 2`, with `γI = γA = δI = δA = 1`. Here `Ase = 0`, so the
  premium refinement is vacuous, while `Aia = 1/3` and the annuity identity still holds.
-/

namespace DomainsTest.Biology.Epidemiology.SEIARDAnnuity

open MeasureTheory
open WantedExt.Biology.SEIARDAnnuityWanted

/-- Susceptibles in instance A: the constant `1/2`. -/
noncomputable def sA : ℝ → ℝ := fun _ => (1/2 : ℝ)

/-- Exposed in instance A: constantly `0`. -/
noncomputable def eA : ℝ → ℝ := fun _ => (0 : ℝ)

/-- Symptomatic infected in instance A: `(1/2) e^{-2t}`. -/
noncomputable def iA : ℝ → ℝ := fun t => (1/2 : ℝ) * Real.exp (-2 * t)

/-- Asymptomatic infected in instance A: constantly `0`. -/
noncomputable def aA : ℝ → ℝ := fun _ => (0 : ℝ)

/-- Recovered in instance A: `(1/2) (1 - e^{-2t})`. -/
noncomputable def rA : ℝ → ℝ := fun t => (1/2 : ℝ) * (1 - Real.exp (-2 * t))

/-- Dead in instance A: constantly `0` (no disease deaths). -/
noncomputable def dA : ℝ → ℝ := fun _ => (0 : ℝ)

lemma hparamsA : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 ∧ (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ (0:ℝ) ≤ 1 ∧
    (0:ℝ) ≤ 2 ∧ (0:ℝ) ≤ 2 ∧ (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 0 := by
  refine ⟨le_rfl, zero_le_one, ?_, zero_le_one, by norm_num, by norm_num, le_rfl,
    le_rfl⟩
  rw [Set.mem_Icc]
  norm_num

lemma hNA : (0:ℝ) < 1 := by norm_num

lemma hNLA : ∀ _t : ℝ, 0 ≤ _t → (0:ℝ) < 1 := fun _ _ => zero_lt_one

lemma hinterestA : (0:ℝ) < 1 := by norm_num

lemma hsA : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt sA (-((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sA t * (iA t + (1:ℝ) * aA t))) t := by
  intro t _
  have hval : (-((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sA t * (iA t + (1:ℝ) * aA t))) = 0 := by
    simp
  rw [hval]
  exact hasDerivAt_const t (1/2 : ℝ)

lemma heA : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt eA ((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sA t * (iA t + (1:ℝ) * aA t) -
      (1:ℝ) * eA t) t := by
  intro t _
  have hval : ((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sA t * (iA t + (1:ℝ) * aA t) -
      (1:ℝ) * eA t) = 0 := by
    unfold eA
    simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma hiA : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt iA ((1/2:ℝ) * (1:ℝ) * eA t - ((2:ℝ) + 0) * iA t) t := by
  intro t _
  refine ((hasDerivAt_const_mul (-2 : ℝ)).exp.const_mul (1/2 : ℝ)).congr_deriv ?_
  simp only [iA, eA]
  ring

lemma haA : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt aA (((1:ℝ) - 1/2) * (1:ℝ) * eA t - ((2:ℝ) + 0) * aA t) t := by
  intro t _
  have hval : (((1:ℝ) - 1/2) * (1:ℝ) * eA t - ((2:ℝ) + 0) * aA t) = 0 := by
    unfold eA aA
    simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma hrA : ∀ t : ℝ, 0 ≤ t → HasDerivAt rA ((2:ℝ) * iA t + (2:ℝ) * aA t) t := by
  intro t _
  refine (((hasDerivAt_const t (1:ℝ)).sub
    ((hasDerivAt_const_mul (-2 : ℝ)).exp)).const_mul (1/2 : ℝ)).congr_deriv ?_
  simp only [iA, aA]
  ring

lemma hdA : ∀ t : ℝ, 0 ≤ t → HasDerivAt dA ((0:ℝ) * iA t + (0:ℝ) * aA t) t := by
  intro t _
  have hval : ((0:ℝ) * iA t + (0:ℝ) * aA t) = 0 := by simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma hfracA : ∀ t : ℝ, 0 ≤ t →
    0 ≤ sA t ∧ 0 ≤ eA t ∧ 0 ≤ iA t ∧ 0 ≤ aA t ∧ 0 ≤ rA t ∧ 0 ≤ dA t ∧
      sA t + eA t + iA t + aA t + rA t + dA t = 1 := by
  intro t ht
  have hexp1 : Real.exp (-2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simp only [sA, eA, iA, aA, rA, dA]
  refine ⟨by norm_num, le_rfl, mul_nonneg (by norm_num) (Real.exp_nonneg _), le_rfl,
    mul_nonneg (by norm_num) (by linarith), le_rfl, by ring⟩

lemma hinitialA : sA 0 + eA 0 + iA 0 + aA 0 = 1 := by
  simp only [sA, eA, iA, aA]
  rw [show (-2:ℝ) * 0 = 0 from mul_zero _, Real.exp_zero]
  norm_num

/-- The theorem applied to instance A: susceptibles present, both annuities positive. -/
theorem mainA_applied :
    IntegrableOn (fun t : ℝ => Real.exp (-1 * t) * (sA t + eA t)) (Set.Ici 0) ∧
    IntegrableOn (fun t : ℝ => Real.exp (-1 * t) * (iA t + aA t)) (Set.Ici 0) ∧
    occupancyAnnuity 1 sA eA + (1 + (2 + 0) / 1) * occupancyAnnuity 1 iA aA = 1 / 1 ∧
    (0 < occupancyAnnuity 1 sA eA →
      0 < 1 - (1 + 2 + 0) * occupancyAnnuity 1 iA aA ∧
      levelPremium 1 sA eA iA aA =
        1 * occupancyAnnuity 1 iA aA / (1 - (1 + 2 + 0) * occupancyAnnuity 1 iA aA) ∧
      levelPremium 1 sA eA iA aA * occupancyAnnuity 1 sA eA = occupancyAnnuity 1 iA aA) :=
  annuity_identity_and_level_premium 0 1 (1/2) 1 2 2 0 0 1 1 (fun _ => 1) sA eA iA aA rA dA
    hparamsA hNA hNLA hinterestA hsA heA hiA haA hrA hdA hfracA rfl rfl hinitialA

/-- Instance A premium annuity: `Ase = 1/2`. -/
theorem annuity_susc_exposed_A : occupancyAnnuity 1 sA eA = 1/2 := by
  unfold occupancyAnnuity
  simp only [sA, eA]
  have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-1*t) * ((1/2:ℝ) + 0))
      (fun t : ℝ => (1/2:ℝ) * Real.exp (-1*t)) (Set.Ici 0) := by
    intro t _
    ring
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_const_mul,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (show (-1:ℝ) < 0 by norm_num) 0,
    show (-1:ℝ) * 0 = 0 from mul_zero _, Real.exp_zero]
  norm_num

/-- Instance A benefit annuity: `Aia = 1/6`. -/
theorem annuity_infected_A : occupancyAnnuity 1 iA aA = 1/6 := by
  unfold occupancyAnnuity
  simp only [iA, aA]
  have hexp3 : ∀ t : ℝ, Real.exp (-1*t) * Real.exp (-2*t) = Real.exp (-3*t) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-1*t) * ((1/2) * Real.exp (-2*t) + 0))
      (fun t : ℝ => (1/2) * Real.exp (-3*t)) (Set.Ici 0) := by
    intro t _
    simp only [add_zero]
    calc Real.exp (-1*t) * ((1/2) * Real.exp (-2*t))
        = (1/2) * (Real.exp (-1*t) * Real.exp (-2*t)) := by ring
      _ = (1/2) * Real.exp (-3*t) := by rw [hexp3]
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_const_mul,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (show (-3:ℝ) < 0 by norm_num) 0,
    show (-3:ℝ) * 0 = 0 from mul_zero _, Real.exp_zero]
  norm_num

/-- Instance A premium annuity is positive. -/
theorem premium_annuity_pos_A : 0 < occupancyAnnuity 1 sA eA := by
  rw [annuity_susc_exposed_A]
  norm_num

/-- Instance A premium denominator is positive. -/
theorem premium_denom_pos_A : 0 < 1 - (1 + 2 + 0) * occupancyAnnuity 1 iA aA :=
  (mainA_applied.2.2.2 premium_annuity_pos_A).1

/-- Instance A level premium: `P = 1/3`. -/
theorem premium_value_A : levelPremium 1 sA eA iA aA = 1/3 := by
  have hconc := (mainA_applied.2.2.2 premium_annuity_pos_A).2.1
  rw [annuity_infected_A] at hconc
  norm_num at hconc
  exact hconc

/-- Instance A premium balances present values. -/
theorem premium_balance_A :
    levelPremium 1 sA eA iA aA * occupancyAnnuity 1 sA eA = occupancyAnnuity 1 iA aA :=
  (mainA_applied.2.2.2 premium_annuity_pos_A).2.2

/-- Instance A annuity identity. -/
theorem identity_holds_A :
    occupancyAnnuity 1 sA eA + (1 + (2 + 0) / 1) * occupancyAnnuity 1 iA aA = 1 / 1 :=
  mainA_applied.2.2.1

/-- Instance A premium-annuity integrand is integrable. -/
theorem integrable_susc_exposed_A :
    IntegrableOn (fun t : ℝ => Real.exp (-1*t) * (sA t + eA t)) (Set.Ici 0) :=
  mainA_applied.1

/-- Instance A benefit-annuity integrand is integrable. -/
theorem integrable_infected_A :
    IntegrableOn (fun t : ℝ => Real.exp (-1*t) * (iA t + aA t)) (Set.Ici 0) :=
  mainA_applied.2.1

/-- Susceptibles in instance B: constantly `0` (everyone starts infected). -/
noncomputable def sB : ℝ → ℝ := fun _ => (0 : ℝ)

/-- Exposed in instance B: constantly `0`. -/
noncomputable def eB : ℝ → ℝ := fun _ => (0 : ℝ)

/-- Symptomatic infected in instance B: `e^{-2t}`. -/
noncomputable def iB : ℝ → ℝ := fun t => Real.exp (-2 * t)

/-- Asymptomatic infected in instance B: constantly `0`. -/
noncomputable def aB : ℝ → ℝ := fun _ => (0 : ℝ)

/-- Recovered in instance B: `(1/2) (1 - e^{-2t})`. -/
noncomputable def rB : ℝ → ℝ := fun t => (1/2 : ℝ) * (1 - Real.exp (-2 * t))

/-- Dead in instance B: `(1/2) (1 - e^{-2t})`. -/
noncomputable def dB : ℝ → ℝ := fun t => (1/2 : ℝ) * (1 - Real.exp (-2 * t))

lemma hparamsB : (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 ∧ (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧ (0:ℝ) ≤ 1 ∧
    (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 := by
  refine ⟨le_rfl, zero_le_one, ?_, zero_le_one, zero_le_one, zero_le_one, zero_le_one,
    zero_le_one⟩
  rw [Set.mem_Icc]
  norm_num

lemma hNB : (0:ℝ) < 1 := by norm_num

lemma hNLB : ∀ _t : ℝ, 0 ≤ _t → (0:ℝ) < 1 := fun _ _ => zero_lt_one

lemma hinterestB : (0:ℝ) < 1 := by norm_num

lemma hsB : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt sB (-((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sB t * (iB t + (1:ℝ) * aB t))) t := by
  intro t _
  have hval : (-((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sB t * (iB t + (1:ℝ) * aB t))) = 0 := by
    simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma heB : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt eB ((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sB t * (iB t + (1:ℝ) * aB t) -
      (1:ℝ) * eB t) t := by
  intro t _
  have hval : ((0:ℝ) * ((1:ℝ) / (fun _ => (1:ℝ)) t) * sB t * (iB t + (1:ℝ) * aB t) -
      (1:ℝ) * eB t) = 0 := by
    unfold eB
    simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma hiB : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt iB ((1/2:ℝ) * (1:ℝ) * eB t - ((1:ℝ) + 1) * iB t) t := by
  intro t _
  refine ((hasDerivAt_const_mul (-2 : ℝ)).exp).congr_deriv ?_
  simp only [iB, eB]
  ring

lemma haB : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt aB (((1:ℝ) - 1/2) * (1:ℝ) * eB t - ((1:ℝ) + 1) * aB t) t := by
  intro t _
  have hval : (((1:ℝ) - 1/2) * (1:ℝ) * eB t - ((1:ℝ) + 1) * aB t) = 0 := by
    unfold eB aB
    simp
  rw [hval]
  exact hasDerivAt_const t (0 : ℝ)

lemma hrB : ∀ t : ℝ, 0 ≤ t → HasDerivAt rB ((1:ℝ) * iB t + (1:ℝ) * aB t) t := by
  intro t _
  refine (((hasDerivAt_const t (1:ℝ)).sub
    ((hasDerivAt_const_mul (-2 : ℝ)).exp)).const_mul (1/2 : ℝ)).congr_deriv ?_
  simp only [iB, aB]
  ring

lemma hdB : ∀ t : ℝ, 0 ≤ t → HasDerivAt dB ((1:ℝ) * iB t + (1:ℝ) * aB t) t := by
  intro t _
  refine (((hasDerivAt_const t (1:ℝ)).sub
    ((hasDerivAt_const_mul (-2 : ℝ)).exp)).const_mul (1/2 : ℝ)).congr_deriv ?_
  simp only [iB, aB]
  ring

lemma hfracB : ∀ t : ℝ, 0 ≤ t →
    0 ≤ sB t ∧ 0 ≤ eB t ∧ 0 ≤ iB t ∧ 0 ≤ aB t ∧ 0 ≤ rB t ∧ 0 ≤ dB t ∧
      sB t + eB t + iB t + aB t + rB t + dB t = 1 := by
  intro t ht
  have hexp1 : Real.exp (-2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simp only [sB, eB, iB, aB, rB, dB]
  refine ⟨le_rfl, le_rfl, Real.exp_nonneg _, le_rfl,
    mul_nonneg (by norm_num) (by linarith), mul_nonneg (by norm_num) (by linarith), by ring⟩

lemma hinitialB : sB 0 + eB 0 + iB 0 + aB 0 = 1 := by
  simp only [sB, eB, iB, aB]
  rw [show (-2:ℝ) * 0 = 0 from mul_zero _, Real.exp_zero]
  norm_num

/-- The theorem applied to instance B: everyone starts infected. -/
theorem mainB_applied :
    IntegrableOn (fun t : ℝ => Real.exp (-1 * t) * (sB t + eB t)) (Set.Ici 0) ∧
    IntegrableOn (fun t : ℝ => Real.exp (-1 * t) * (iB t + aB t)) (Set.Ici 0) ∧
    occupancyAnnuity 1 sB eB + (1 + (1 + 1) / 1) * occupancyAnnuity 1 iB aB = 1 / 1 ∧
    (0 < occupancyAnnuity 1 sB eB →
      0 < 1 - (1 + 1 + 1) * occupancyAnnuity 1 iB aB ∧
      levelPremium 1 sB eB iB aB =
        1 * occupancyAnnuity 1 iB aB / (1 - (1 + 1 + 1) * occupancyAnnuity 1 iB aB) ∧
      levelPremium 1 sB eB iB aB * occupancyAnnuity 1 sB eB = occupancyAnnuity 1 iB aB) :=
  annuity_identity_and_level_premium 0 1 (1/2) 1 1 1 1 1 1 1 (fun _ => 1) sB eB iB aB rB dB
    hparamsB hNB hNLB hinterestB hsB heB hiB haB hrB hdB hfracB rfl rfl hinitialB

/-- Instance B premium annuity vanishes: `Ase = 0`. -/
theorem annuity_susc_exposed_B : occupancyAnnuity 1 sB eB = 0 := by
  unfold occupancyAnnuity
  simp only [sB, eB]
  have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-1*t) * ((0:ℝ) + 0))
      (fun t => (0:ℝ) * Real.exp (-1*t)) (Set.Ici 0) := by
    intro t _
    simp
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_const_mul]
  simp

/-- Instance B benefit annuity: `Aia = 1/3`. -/
theorem annuity_infected_B : occupancyAnnuity 1 iB aB = 1/3 := by
  unfold occupancyAnnuity
  simp only [iB, aB]
  have hexp3 : ∀ t : ℝ, Real.exp (-1*t) * Real.exp (-2*t) = Real.exp (-3*t) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  have hcongr : Set.EqOn (fun t : ℝ => Real.exp (-1*t) * (Real.exp (-2*t) + 0))
      (fun t : ℝ => Real.exp (-3*t)) (Set.Ici 0) := by
    intro t _
    simp only [add_zero]
    exact hexp3 t
  rw [setIntegral_congr_fun measurableSet_Ici hcongr,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (show (-3:ℝ) < 0 by norm_num) 0,
    show (-3:ℝ) * 0 = 0 from mul_zero _, Real.exp_zero]
  norm_num

/-- Instance B annuity identity. -/
theorem identity_holds_B :
    occupancyAnnuity 1 sB eB + (1 + (1 + 1) / 1) * occupancyAnnuity 1 iB aB = 1 / 1 :=
  mainB_applied.2.2.1

/-- Instance B premium refinement is vacuous: the premium annuity is not positive. -/
theorem premium_vacuous_B : ¬ 0 < occupancyAnnuity 1 sB eB := by
  rw [annuity_susc_exposed_B]
  exact lt_irrefl 0

end DomainsTest.Biology.Epidemiology.SEIARDAnnuity
