/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.DiverselyNaive
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Tests of the exploitation cutoff

The zero menu (constant-zero tastes, costs, transfers and selections) with
Lebesgue measure on `[0, 1]` is feasible and optimal, and the exploitation
cutoff is `θhat = 1` since no contract is exploitative. The cutoff theorem
also gives the no-inversion corollary directly. At the level of definitions,
a constant transfer of `2` at action `1 / 2` is exploitative for `u = id`
while a constant transfer of `0` is not.

A two-contract menu with distinct tastes separates types at `1 / 2`: low
types face the constant transfer `1`, high types the transfer `3 * a - 1`.
The menu is feasible, high-type contracts are exploitative while low-type
ones are not, and self-selection yields the cutoff `θhat = 1 / 2` through
no-inversion.
-/

namespace DomainsTest.Economics.DiverselyNaive

open MathlibExt.Economics.DiverselyNaiveWanted

/-- Lebesgue measure restricted to `[0, 1]`: the type distribution. -/
private noncomputable def μ0 : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)

/-- The distribution function of `μ0`. -/
private noncomputable def F0 : ℝ → ℝ := fun x => (μ0 (Set.Iic x)).toReal

private theorem μ0_isProbability : MeasureTheory.IsProbabilityMeasure μ0 := by
  refine ⟨?_⟩
  change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
    Set.univ = 1
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

private theorem μ0_supp : μ0 (Set.Icc (0 : ℝ) 1) = 1 := by
  change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
    (Set.Icc (0 : ℝ) 1) = 1
  rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private theorem iic_inter_icc (x : ℝ) :
    Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min x 1) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3⟩

private theorem F0_eq (x : ℝ) : F0 x = max (min x 1) 0 := by
  have hvol : μ0 (Set.Iic x) = ENNReal.ofReal (min x 1) := by
    change MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
      (Set.Iic x) = _
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic, iic_inter_icc,
      Real.volume_Icc, sub_zero]
  change (μ0 (Set.Iic x)).toReal = _
  rw [hvol]
  rcases le_total 0 (min x 1) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]

private theorem F0_cont : Continuous F0 := by
  have heq : F0 = fun x => max (min x 1) 0 := funext F0_eq
  rw [heq]
  exact (continuous_id.min continuous_const).max continuous_const

private theorem F0_strictMono : StrictMonoOn F0 (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [F0_eq, F0_eq]
  have ha1 : a ≤ 1 := (Set.mem_Icc.mp ha).2
  have ha0 : (0 : ℝ) ≤ a := (Set.mem_Icc.mp ha).1
  have hb1 : b ≤ 1 := (Set.mem_Icc.mp hb).2
  have hb0 : (0 : ℝ) ≤ b := (Set.mem_Icc.mp hb).1
  rw [min_eq_left ha1, min_eq_left hb1, max_eq_left ha0, max_eq_left hb0]
  exact hab

private theorem zero_isFeasible : IsMenuFeasible (fun _ : ℝ => (0 : ℝ))
    (fun _ : ℝ => (0 : ℝ)) (fun _ _ => (0 : EReal)) (fun _ : ℝ => (0 : ℝ))
    (fun _ : ℝ => (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ _ a _
    exact EReal.zero_ne_bot
  · intro θ _
    refine ⟨Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, EReal.zero_ne_top, ?_⟩
    intro a' _
    change (0 : ℝ) - (0 : EReal).toReal ≤ (0 : ℝ) - (0 : EReal).toReal
    rw [EReal.toReal_zero]
  · intro θ _
    refine ⟨Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, EReal.zero_ne_top, ?_⟩
    intro a' _
    change (0 : ℝ) - (0 : EReal).toReal ≤ (0 : ℝ) - (0 : EReal).toReal
    rw [EReal.toReal_zero]
  · intro θ _
    change (0 : ℝ) ≤ θ * ((0 : ℝ) - (0 : EReal).toReal) + (1 - θ) * ((0 : ℝ) - (0 : EReal).toReal)
    rw [EReal.toReal_zero]
    simp
  · intro θ _ θ' _
    change θ * ((0 : ℝ) - (0 : EReal).toReal) + (1 - θ) * ((0 : ℝ) - (0 : EReal).toReal) ≤
      θ * ((0 : ℝ) - (0 : EReal).toReal) + (1 - θ) * ((0 : ℝ) - (0 : EReal).toReal)
    rw [EReal.toReal_zero]

private theorem zero_integrand : (fun θ => principalProfit
    ((fun _ _ => (0 : EReal)) θ) (fun _ : ℝ => (0 : ℝ))
    ((fun _ : ℝ => (0 : ℝ)) θ)) = fun _ => (0 : ℝ) := by
  funext θ
  change (0 : EReal).toReal - (0 : ℝ) = 0
  rw [EReal.toReal_zero, sub_zero]

private theorem zero_isIntegrable : MeasureTheory.Integrable
    (fun θ => principalProfit ((fun _ _ => (0 : EReal)) θ) (fun _ : ℝ => (0 : ℝ))
      ((fun _ : ℝ => (0 : ℝ)) θ)) μ0 := by
  have hprob := μ0_isProbability
  rw [zero_integrand]
  exact MeasureTheory.integrable_const 0

private theorem zero_expectedProfit : expectedProfit μ0 (fun _ _ => (0 : EReal))
    (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) = 0 := by
  change MeasureTheory.integral μ0 (fun θ => principalProfit
    ((fun _ _ => (0 : EReal)) θ) (fun _ : ℝ => (0 : ℝ))
    ((fun _ : ℝ => (0 : ℝ)) θ)) = 0
  rw [zero_integrand]
  exact MeasureTheory.integral_zero _ _

private theorem zero_isOptimal (T' : ℝ → Contract) (Au' Av' : ℝ → ℝ)
    (hfeas : IsMenuFeasible (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) T' Au' Av')
    (hInt : MeasureTheory.Integrable
      (fun θ => principalProfit (T' θ) (fun _ : ℝ => (0 : ℝ)) (Av' θ)) μ0) :
    expectedProfit μ0 T' (fun _ : ℝ => (0 : ℝ)) Av' ≤
      expectedProfit μ0 (fun _ _ => (0 : EReal)) (fun _ : ℝ => (0 : ℝ))
        (fun _ : ℝ => (0 : ℝ)) := by
  have hprob := μ0_isProbability
  rw [zero_expectedProfit]
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      principalProfit (T' θ) (fun _ : ℝ => (0 : ℝ)) (Av' θ) ≤ 0 := by
    intro θ hθ
    obtain ⟨_, hbru, hbrv, hpart, _⟩ := hfeas
    have hu' := hbru θ hθ
    have hv' := hbrv θ hθ
    obtain ⟨hau_mem, hau_all, hau_max⟩ := hu'
    obtain ⟨hav_mem, hav_all, hav_max⟩ := hv'
    have h1 := hau_max (Av' θ) ⟨hav_all, hav_mem⟩
    have h2 := hav_max (Au' θ) ⟨hau_all, hau_mem⟩
    have hpay : pay (T' θ) (Au' θ) = pay (T' θ) (Av' θ) := by
      have h1' : (0 : ℝ) - pay (T' θ) (Av' θ) ≤ (0 : ℝ) - pay (T' θ) (Au' θ) := h1
      have h2' : (0 : ℝ) - pay (T' θ) (Au' θ) ≤ (0 : ℝ) - pay (T' θ) (Av' θ) := h2
      linarith
    have hpart' := hpart θ hθ
    have hval : (0 : ℝ) ≤ (0 : ℝ) - pay (T' θ) (Au' θ) := by
      have hAB : (0 : ℝ) - pay (T' θ) (Au' θ) = (0 : ℝ) - pay (T' θ) (Av' θ) := by
        rw [hpay]
      have hpart'' : (0 : ℝ) ≤ θ * ((0 : ℝ) - pay (T' θ) (Au' θ)) +
          (1 - θ) * ((0 : ℝ) - pay (T' θ) (Av' θ)) := hpart'
      rw [← hAB, ← add_mul] at hpart''
      have hsum : θ + (1 - θ) = (1 : ℝ) := by linarith
      rw [hsum, one_mul] at hpart''
      exact hpart''
    change pay (T' θ) (Av' θ) - (0 : ℝ) ≤ 0
    rw [← hpay]
    linarith
  have hae : (fun θ => principalProfit (T' θ) (fun _ : ℝ => (0 : ℝ)) (Av' θ)) ≤ᵐ[μ0]
      fun _ => (0 : ℝ) := by
    have hsupp : ∀ᵐ θ ∂μ0, θ ∈ Set.Icc (0 : ℝ) 1 :=
      MeasureTheory.ae_restrict_mem measurableSet_Icc
    exact hsupp.mono (fun θ hθ => hpoint θ hθ)
  have hmono := MeasureTheory.integral_mono_ae hInt
    (MeasureTheory.integrable_const 0) hae
  have hg : MeasureTheory.integral μ0 (fun x => (fun _ : ℝ => (0 : ℝ)) x) = 0 :=
    MeasureTheory.integral_zero _ _
  rw [hg] at hmono
  change MeasureTheory.integral μ0 (fun θ => principalProfit (T' θ)
    (fun _ : ℝ => (0 : ℝ)) (Av' θ)) ≤ 0
  exact hmono

/-- The zero menu is optimal with cutoff `θhat = 1`: no contract is
exploitative, so every type lies below the cutoff. -/
example : ∃ θhat ∈ Set.Icc (0 : ℝ) 1,
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, θhat < θ →
      Exploitative (fun _ : ℝ => (0 : ℝ)) ((fun _ _ => (0 : EReal)) θ)
        ((fun _ : ℝ => (0 : ℝ)) θ)) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < θhat →
      ¬Exploitative (fun _ : ℝ => (0 : ℝ)) ((fun _ _ => (0 : EReal)) θ)
        ((fun _ : ℝ => (0 : ℝ)) θ)) ∧
    θhat = 1 := by
  obtain ⟨θhat, hmem, h1, h2⟩ := diverselyNaive_exploitation_cutoff
    (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) F0
    (fun _ _ => (0 : EReal)) (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) μ0
    continuous_const.continuousOn rfl continuous_const.continuousOn
    monotoneOn_const μ0_isProbability μ0_supp (fun x => rfl) F0_cont
    F0_strictMono zero_isFeasible zero_isIntegrable zero_isOptimal
  have hnone : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ¬Exploitative (fun _ : ℝ => (0 : ℝ)) ((fun _ _ => (0 : EReal)) θ)
        ((fun _ : ℝ => (0 : ℝ)) θ) := by
    intro θ _
    change ¬ (0 : ℝ) < (0 : EReal).toReal
    rw [EReal.toReal_zero]
    exact lt_irrefl 0
  have hle : θhat ≤ 1 := (Set.mem_Icc.mp hmem).2
  have heq : θhat = 1 := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hmid_mem : (θhat + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have h0 : (0 : ℝ) ≤ θhat := (Set.mem_Icc.mp hmem).1
          linarith
        · linarith
      have hmid_lt : θhat < (θhat + 1) / 2 := by linarith
      exact hnone _ hmid_mem (h1 _ hmid_mem hmid_lt)
    · exact heq
  exact ⟨θhat, hmem, h1, h2, heq⟩

/-- No inverted pair: a lower type facing an exploitative contract forces all
higher types to face exploitative contracts. -/
example (u v c F : ℝ → ℝ) (T : ℝ → Contract) (Au Av : ℝ → ℝ)
    (μ : MeasureTheory.Measure ℝ)
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) (hu0 : u 0 = 0)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hc : MonotoneOn c (Set.Icc (0 : ℝ) 1))
    (hμ : MeasureTheory.IsProbabilityMeasure μ)
    (hsupp : μ (Set.Icc (0 : ℝ) 1) = 1)
    (hF : ∀ x : ℝ, F x = (μ (Set.Iic x)).toReal)
    (hFcont : Continuous F)
    (hFsupp : StrictMonoOn F (Set.Icc (0 : ℝ) 1))
    (hfeas : IsMenuFeasible u v T Au Av)
    (hInt : MeasureTheory.Integrable
      (fun θ => principalProfit (T θ) c (Av θ)) μ)
    (hOpt : ∀ T' : ℝ → Contract, ∀ Au' Av' : ℝ → ℝ,
      IsMenuFeasible u v T' Au' Av' →
      MeasureTheory.Integrable (fun θ => principalProfit (T' θ) c (Av' θ)) μ →
      expectedProfit μ T' c Av' ≤ expectedProfit μ T c Av)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hlt : θ₁ < θ₂) (hexp : Exploitative u (T θ₁) (Av θ₁)) :
    Exploitative u (T θ₂) (Av θ₂) := by
  obtain ⟨θhat, _, h1, h2⟩ := diverselyNaive_exploitation_cutoff u v c F T Au Av
    μ hu hu0 hv hc hμ hsupp hF hFcont hFsupp hfeas hInt hOpt
  rcases lt_or_ge θhat θ₂ with h | h
  · exact h1 θ₂ h₂ h
  · exact absurd hexp (h2 θ₁ h₁ (lt_of_lt_of_le hlt h))

/-- A constant transfer of `2` at action `1 / 2` is exploitative for `u = id`. -/
example : Exploitative (fun a => a) (fun _ => ((2 : ℝ) : EReal)) (1/2 : ℝ) := by
  change (1/2 : ℝ) < (((2 : ℝ) : EReal)).toReal
  rw [EReal.toReal_coe]
  linarith

/-- A constant transfer of `0` at action `1 / 2` is not exploitative for `u = id`. -/
example : ¬Exploitative (fun a => a) (fun _ => ((0 : ℝ) : EReal)) (1/2 : ℝ) := by
  change ¬ (1/2 : ℝ) < (((0 : ℝ) : EReal)).toReal
  rw [EReal.toReal_coe]
  linarith

/-- Period-1 tastes for the two-contract menu: the identity. -/
private def u01 : ℝ → ℝ := fun a => a

/-- Period-2 tastes for the two-contract menu: steeper than `u01`. -/
private def v01 : ℝ → ℝ := fun a => 4 * a

/-- Low-type contract: constant transfer `1` on all actions. -/
private def t0 : Contract := fun _ => ((1 : ℝ) : EReal)

/-- High-type contract: transfer `3 * a - 1` on all actions. -/
private def t1 : Contract := fun a => ((3 * a - 1 : ℝ) : EReal)

open scoped Classical in
/-- Two-contract menu: types `θ ≤ 1 / 2` get `t0`, higher types get `t1`. -/
private noncomputable def T01 : ℝ → Contract :=
  fun θ => if θ ≤ 1 / 2 then t0 else t1

open scoped Classical in
/-- Period-2 selections under `u01`: action `1` for low types, `0` for high types. -/
private noncomputable def Au01 : ℝ → ℝ := fun θ => if θ ≤ 1 / 2 then 1 else 0

/-- Period-2 selections under `v01`: action `1` for every type. -/
private def Av01 : ℝ → ℝ := fun _ => 1

private theorem T01_le {θ : ℝ} (h : θ ≤ 1 / 2) : T01 θ = t0 := by
  unfold T01
  exact ite_eq_left h

private theorem T01_gt {θ : ℝ} (h : ¬θ ≤ 1 / 2) : T01 θ = t1 := by
  unfold T01
  exact ite_eq_right h

private theorem Au01_le {θ : ℝ} (h : θ ≤ 1 / 2) : Au01 θ = 1 := by
  unfold Au01
  exact ite_eq_left h

private theorem Au01_gt {θ : ℝ} (h : ¬θ ≤ 1 / 2) : Au01 θ = 0 := by
  unfold Au01
  exact ite_eq_right h

private theorem t0_apply (a : ℝ) : t0 a = ((1 : ℝ) : EReal) := rfl

private theorem t1_apply (a : ℝ) : t1 a = ((3 * a - 1 : ℝ) : EReal) := rfl

private theorem u01_apply (a : ℝ) : u01 a = a := rfl

private theorem v01_apply (a : ℝ) : v01 a = 4 * a := rfl

private theorem Av01_apply (θ : ℝ) : Av01 θ = 1 := rfl

private theorem pay_t0 (a : ℝ) : pay t0 a = 1 := by
  unfold pay
  rw [t0_apply, EReal.toReal_coe]

private theorem pay_t1 (a : ℝ) : pay t1 a = 3 * a - 1 := by
  unfold pay
  rw [t1_apply, EReal.toReal_coe]

/-- The two-contract menu is feasible: all transfers are finite, the stated
selections are best responses, participation holds with equality for low
types, and no type gains by misreporting. -/
private theorem T01_isFeasible : IsMenuFeasible u01 v01 T01 Au01 Av01 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ _ a _
    by_cases h : θ ≤ 1 / 2
    · rw [T01_le h, t0_apply]
      exact EReal.coe_ne_bot _
    · rw [T01_gt h, t1_apply]
      exact EReal.coe_ne_bot _
  · intro θ _
    by_cases h : θ ≤ 1 / 2
    · rw [T01_le h, Au01_le h]
      refine ⟨Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · change t0 1 ≠ ⊤
        rw [t0_apply]
        exact EReal.coe_ne_top _
      · intro a' ha'
        obtain ⟨_, hmem⟩ := (Set.mem_inter_iff _ _ _).mp ha'
        have hb1 : a' ≤ 1 := (Set.mem_Icc.mp hmem).2
        simp only [u01_apply, pay_t0]
        linarith
    · rw [T01_gt h, Au01_gt h]
      refine ⟨Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · change t1 0 ≠ ⊤
        rw [t1_apply]
        exact EReal.coe_ne_top _
      · intro a' ha'
        obtain ⟨_, hmem⟩ := (Set.mem_inter_iff _ _ _).mp ha'
        have hb0 : (0 : ℝ) ≤ a' := (Set.mem_Icc.mp hmem).1
        simp only [u01_apply, pay_t1]
        linarith
  · intro θ _
    by_cases h : θ ≤ 1 / 2
    · rw [T01_le h, Av01_apply]
      refine ⟨Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · change t0 1 ≠ ⊤
        rw [t0_apply]
        exact EReal.coe_ne_top _
      · intro a' ha'
        obtain ⟨_, hmem⟩ := (Set.mem_inter_iff _ _ _).mp ha'
        have hb1 : a' ≤ 1 := (Set.mem_Icc.mp hmem).2
        simp only [v01_apply, pay_t0]
        linarith
    · rw [T01_gt h, Av01_apply]
      refine ⟨Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · change t1 1 ≠ ⊤
        rw [t1_apply]
        exact EReal.coe_ne_top _
      · intro a' ha'
        obtain ⟨_, hmem⟩ := (Set.mem_inter_iff _ _ _).mp ha'
        have hb1 : a' ≤ 1 := (Set.mem_Icc.mp hmem).2
        simp only [v01_apply, pay_t1]
        linarith
  · intro θ hθ
    have hb0 : (0 : ℝ) ≤ θ := (Set.mem_Icc.mp hθ).1
    have hb1 : θ ≤ 1 := (Set.mem_Icc.mp hθ).2
    by_cases h : θ ≤ 1 / 2
    · rw [T01_le h, Au01_le h, Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t0]
      linarith
    · rw [T01_gt h, Au01_gt h, Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t1]
      linarith
  · intro θ hθ θ' _
    have hb0 : (0 : ℝ) ≤ θ := (Set.mem_Icc.mp hθ).1
    have hb1 : θ ≤ 1 := (Set.mem_Icc.mp hθ).2
    by_cases hθ : θ ≤ 1 / 2 <;> by_cases hθ' : θ' ≤ 1 / 2
    · rw [T01_le hθ, Au01_le hθ, T01_le hθ', Au01_le hθ']
      simp only [Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t0]
      linarith
    · rw [T01_le hθ, Au01_le hθ, T01_gt hθ', Au01_gt hθ']
      simp only [Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t0, pay_t1]
      linarith
    · rw [T01_gt hθ, Au01_gt hθ, T01_le hθ', Au01_le hθ']
      simp only [Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t0, pay_t1]
      linarith
    · rw [T01_gt hθ, Au01_gt hθ, T01_gt hθ', Au01_gt hθ']
      simp only [Av01_apply]
      unfold perceivedValue
      simp only [u01_apply, pay_t1]
      linarith

/-- No inverted pair in the two-contract menu: self-selection alone forces
exploitation upward. The two incentive constraints are inconsistent with an
exploitative low type and a non-exploitative high type. -/
private theorem T01_noInversion {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : θ₁ < θ₂)
    (hexp : Exploitative u01 (T01 θ₁) (Av01 θ₁)) :
    Exploitative u01 (T01 θ₂) (Av01 θ₂) := by
  obtain ⟨_, _, _, _, hic⟩ := T01_isFeasible
  have h10 : (0 : ℝ) ≤ θ₁ := (Set.mem_Icc.mp h₁).1
  have h11 : θ₁ ≤ 1 := (Set.mem_Icc.mp h₁).2
  have hi := hic θ₁ h₁ θ₂ h₂
  have hii := hic θ₂ h₂ θ₁ h₁
  unfold perceivedValue at hi hii
  unfold Exploitative at hexp ⊢
  by_contra hcon
  simp only [not_lt] at hcon
  nlinarith

/-- The two-contract menu has distinct tastes: `u01 ≠ v01`. -/
example : u01 ≠ v01 := by
  intro h
  have h1 := congrFun h 1
  simp only [u01_apply, v01_apply] at h1
  norm_num at h1

/-- The high-type contract has non-constant transfers: `-1` at `0`, `2` at `1`. -/
example : pay t1 0 = -1 ∧ pay t1 1 = 2 := by
  simp only [pay_t1]
  norm_num

/-- The two-contract menu has cutoff `θhat = 1 / 2`: high-type contracts are
exploitative and low-type ones are not, by self-selection through
no-inversion. -/
example : ∃ θhat ∈ Set.Icc (0 : ℝ) 1,
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, θhat < θ →
      Exploitative u01 (T01 θ) (Av01 θ)) ∧
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < θhat →
      ¬Exploitative u01 (T01 θ) (Av01 θ)) ∧
    θhat = 1 / 2 := by
  refine ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_, ?_, rfl⟩
  · intro θ hθ hlt
    have hb0 : (0 : ℝ) ≤ θ := (Set.mem_Icc.mp hθ).1
    have hb1 : θ ≤ 1 := (Set.mem_Icc.mp hθ).2
    have hm_mem : (1 / 2 + θ) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have hm_gt : (1 : ℝ) / 2 < (1 / 2 + θ) / 2 := by linarith
    have hm_lt : (1 / 2 + θ) / 2 < θ := by linarith
    have hexp_m : Exploitative u01 (T01 ((1 / 2 + θ) / 2))
        (Av01 ((1 / 2 + θ) / 2)) := by
      have hne : ¬(1 / 2 + θ) / 2 ≤ 1 / 2 := not_le.mpr hm_gt
      rw [T01_gt hne, Av01_apply]
      unfold Exploitative
      simp only [u01_apply, pay_t1]
      norm_num
    exact T01_noInversion hm_mem hθ hm_lt hexp_m
  · intro θ hθ hlt hexp
    have hhalf : (1 : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    have hexp_half := T01_noInversion hθ hhalf hlt hexp
    have hne : ¬Exploitative u01 (T01 (1 / 2)) (Av01 (1 / 2)) := by
      have hle : (1 : ℝ) / 2 ≤ 1 / 2 := le_refl _
      rw [T01_le hle, Av01_apply]
      unfold Exploitative
      simp only [u01_apply, pay_t0]
      norm_num
    exact absurd hexp_half hne

end DomainsTest.Economics.DiverselyNaive
