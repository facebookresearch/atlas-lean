/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasiSteadyStateSlidingModes
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for quasi-steady-state manifolds as sliding modes

A concrete attracting two-species binomial fast system with a nonconstant denominator
exercises the manifold coincidence and sliding signs. The tests also cover the dominance
bound at an interior point and the explicit converse-failure data at an interior tolerance.

## References

* V. Noel, D. Grigoriev, S. Vakulenko and O. Radulescu, "Tropical Geometries and
  Dynamics of Biochemical Networks Application to Hybrid Cell Cycle Models",
  Electronic Notes in Theoretical Computer Science 284 (2012), 75–91, Theorem 1
  (the first two clauses, in the source's general QE/QSS setting),
  https://doi.org/10.1016/j.entcs.2012.05.016;
  arXiv:1109.4085, https://doi.org/10.48550/arXiv.1109.4085. The fast-system
  formulation and the explicit example of the third clause are not in the source.
-/

namespace DomainsTest.Biology.QuasiSteadyStateSlidingModes

open WantedExt.Biology.QuasiSteadyStateSlidingModesWanted

/-- A concrete fast system on two species: flux `2 x₁²x₂ - 3 x₂` in direction
`(-1, 0)` over the nonconstant denominator `1 + x₁`. -/
private def s₁ : BinomialFastSystem 2 1 :=
  ⟨2, 3, fun i => if i = 0 then 2 else 1, fun i => if i = 0 then 0 else 1,
    fun i => if i = 0 then -1 else 0, fun _ => 1,
    fun k i => if i = 0 then k.val else 0⟩

/-- Positivity of the first coefficient of `s₁`. -/
private theorem s₁_pos₁ : (0:ℝ) < s₁.c₁ := by norm_num [s₁]

/-- Positivity of the second coefficient of `s₁`. -/
private theorem s₁_pos₂ : (0:ℝ) < s₁.c₂ := by norm_num [s₁]

/-- The exponents of `s₁` differ. -/
private theorem s₁_ne : s₁.α ≠ s₁.β := by
  intro h
  have h0 := congrFun h 0
  simp [s₁] at h0

/-- The fast direction of `s₁` is nonzero. -/
private theorem s₁_ν : s₁.ν ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [s₁] at h0

/-- Positivity of the denominator coefficients of `s₁`. -/
private theorem s₁_b : ∀ k, 0 < s₁.b k := fun k => by norm_num [s₁]

/-- Injectivity of the denominator exponents of `s₁`. -/
private theorem s₁_γ : Function.Injective s₁.γ := by
  intro k₁ k₂ h
  exact Fin.ext (by simpa [s₁] using congrFun h 0)

/-- First component of the normal covector of `s₁`. -/
private theorem s₁_normal0 : normal s₁ 0 = 2 := by simp [s₁, normal]

/-- Second component of the normal covector of `s₁`. -/
private theorem s₁_normal1 : normal s₁ 1 = 0 := by simp [s₁, normal]

/-- First coefficient of `s₁`. -/
private theorem s₁_c₁ : s₁.c₁ = 2 := rfl

/-- Second coefficient of `s₁`. -/
private theorem s₁_c₂ : s₁.c₂ = 3 := rfl

/-- A concrete point of the balance hyperplane of `s₁`. -/
private noncomputable def u₀ : Fin 2 → ℝ :=
  fun i => if i = 0 then (Real.log 3 - Real.log 2) / 2 else 0

/-- `u₀` lies on the balance hyperplane of `s₁`. -/
private theorem u₀_mem : u₀ ∈ balanceHyperplane s₁ := by
  simp only [balanceHyperplane, Set.mem_ofPred_eq, normalComponent]
  rw [Fin.sum_univ_two, s₁_normal0, s₁_normal1, s₁_c₁, s₁_c₂]
  have e0 : u₀ 0 = (Real.log 3 - Real.log 2) / 2 := rfl
  have e1 : u₀ 1 = 0 := rfl
  rw [e0, e1]
  ring

/-- The normal velocity has a strictly negative derivative at every balance point. -/
private theorem s₁_attracting : IsNormallyAttracting s₁ := by
  intro u hu
  have hbal : 2 * Real.exp (u 0) ^ 2 * Real.exp (u 1) = 3 * Real.exp (u 1) := by
    obtain ⟨⟨-, -, -, hb, -⟩, -, -⟩ :=
      binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
    have h : u ∈ balanceSet s₁ := hb.symm ▸ hu
    simpa [balanceSet, monomial, s₁, Fin.prod_univ_two, mul_assoc] using h
  have hE : HasDerivAt (fun t : ℝ => Real.exp (u 0 + t * 2))
      (Real.exp (u 0) * 2) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp 0
      (((hasDerivAt_id' (0 : ℝ)).mul_const 2).const_add (u 0))
  have hN : HasDerivAt
      (fun t : ℝ => -2 * (2 * Real.exp (u 0 + t * 2) ^ 2 * Real.exp (u 1) -
        3 * Real.exp (u 1))) (-16 * Real.exp (u 0) ^ 2 * Real.exp (u 1)) 0 := by
    convert ((((hE.mul hE).const_mul 2).mul_const (Real.exp (u 1))).sub
      (hasDerivAt_const (0 : ℝ) (3 * Real.exp (u 1)))).const_mul (-2) using 1
    · ext t
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    · ring
  have hD := (hE.const_add 1).mul hE
  have hDpos : 0 < (1 + Real.exp (u 0)) * Real.exp (u 0) :=
    mul_pos (by linarith [Real.exp_pos (u 0)]) (Real.exp_pos _)
  have hDne : (1 + Real.exp (u 0 + 0 * 2)) * Real.exp (u 0 + 0 * 2) ≠ 0 := by
    simpa using ne_of_gt hDpos
  have hderiv := hN.div hD hDne
  have hzero : 2 * Real.exp (u 0) ^ 2 * Real.exp (u 1) -
      3 * Real.exp (u 1) = 0 := sub_eq_zero.mpr hbal
  simp only [Pi.mul_apply, zero_mul, add_zero] at hderiv
  simp only [hzero, mul_zero, zero_mul, sub_zero] at hderiv
  refine ⟨(-16 * Real.exp (u 0) ^ 2 * Real.exp (u 1)) /
    ((1 + Real.exp (u 0)) * Real.exp (u 0)), ?_, ?_⟩
  · exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (Real.exp_pos _)))
        (Real.exp_pos _)) hDpos
  · convert hderiv using 1
    · ext t
      simp [normalComponent, smoothFast, denominator, monomial, normal, s₁,
        Fin.sum_univ_two, Fin.prod_univ_two]; ring
    · field_simp [ne_of_gt hDpos]

/-- An interior tolerance for the converse-failure example. -/
private noncomputable def δ₀ : ℝ := Real.log (5 / 4) / 2

/-- `δ₀` is an admissible tolerance. -/
private theorem δ₀_mem : δ₀ ∈ Set.Ioo (0:ℝ) (Real.log (5 / 4)) := by
  have hpos : (0:ℝ) < Real.log (5 / 4) := Real.log_pos (by norm_num)
  simp only [δ₀]
  refine ⟨by linarith, by linarith⟩

/-- Positivity of `δ₀`. -/
private theorem δ₀_pos : 0 < δ₀ := (Set.mem_Ioo.mp δ₀_mem).1

/-- The normal covector of `s₁` is nonzero, with first component `2`. -/
example : normal s₁ 0 = 2 ∧ normal s₁ ≠ 0 := by
  obtain ⟨⟨hn, -, -, -, -⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  exact ⟨s₁_normal0, hn⟩

/-- The balance hyperplane of `s₁` is nonempty. -/
example : (balanceHyperplane s₁).Nonempty := by
  obtain ⟨⟨-, hne, -, -, -⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  exact hne

/-- The smooth fast field of `s₁` vanishes at `u₀`. -/
example : smoothFast s₁ u₀ = 0 := by
  obtain ⟨⟨-, -, hz, hb, -⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  have h : u₀ ∈ balanceSet s₁ := by
    rw [hb]
    exact u₀_mem
  have h2 : u₀ ∈ {u | smoothFast s₁ u = 0} := by
    rw [hz]
    exact h
  exact h2

/-- `u₀` lies in the balance set of `s₁`. -/
example : u₀ ∈ balanceSet s₁ := by
  obtain ⟨⟨-, -, -, hb, -⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  rw [hb]
  exact u₀_mem

/-- `u₀` lies in the tropical variety of `s₁`. -/
example : u₀ ∈ tropicalVariety s₁ := by
  obtain ⟨⟨-, -, -, -, ht⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  rw [ht]
  exact u₀_mem

/-- The tropical variety and the balance set of `s₁` coincide. -/
example : tropicalVariety s₁ = balanceSet s₁ := by
  obtain ⟨⟨-, -, -, hb, ht⟩, -, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  exact ht.trans hb.symm

/-- The proved normal attraction gives inward-pointing tropical branches at `u₀`. -/
example :
    0 < normalComponent s₁ (tropicalBranch s₁ false u₀) ∧
    normalComponent s₁ (tropicalBranch s₁ true u₀) < 0 := by
  obtain ⟨-, himp, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  have h := himp s₁_attracting u₀ u₀_mem
  exact ⟨h.1, h.2.1⟩

/-- The two branch normal components at `u₀` have opposite strict signs. -/
example :
    normalComponent s₁ (tropicalBranch s₁ false u₀) *
      normalComponent s₁ (tropicalBranch s₁ true u₀) < 0 := by
  obtain ⟨-, himp, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  have h := himp s₁_attracting u₀ u₀_mem
  exact mul_neg_of_pos_of_neg h.1 h.2.1

/-- A strictly interior convex combination vanishes in the normal direction at `u₀`. -/
example :
    ∃ θ ∈ Set.Ioo (0:ℝ) 1,
      normalComponent s₁ ((1 - θ) • tropicalBranch s₁ false u₀ +
        θ • tropicalBranch s₁ true u₀) = 0 := by
  obtain ⟨-, himp, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  exact (himp s₁_attracting u₀ u₀_mem).2.2

/-- The dominance bound at the interior point `(1, 1)`. -/
example : Real.log ((1:ℝ) / 4) + Real.log 2 < 0 := by
  obtain ⟨-, -, hdom, -⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  have hx : (fun _ => (1:ℝ)) ∈ exampleDomain := ⟨one_pos, one_pos, by norm_num⟩
  exact hdom _ hx

/-- The sliding interval sits inside `(0, 1)` and the smooth trace stays in the domain. -/
example : ∃ T : ℝ, T ∈ Set.Ioo (0:ℝ) 1 ∧
    (∀ t ∈ Set.Icc 0 T, exampleSmoothTrace t ∈ exampleDomain) := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  exact ⟨T, ⟨lt_trans h0 (lt_trans h1 h2), h3⟩, hdom⟩

/-- The smooth trace solves the ODE at the departure time. -/
example : ∃ τ T : ℝ, τ ∈ Set.Ioo (0:ℝ) T ∧
    HasDerivAt exampleSmoothTrace (exampleSmooth (exampleSmoothTrace τ)) τ := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  exact ⟨τ, T, ⟨lt_trans h0 h1, h2⟩, hode τ ⟨lt_trans h0 h1, h2⟩⟩

/-- The sliding trace is continuous on the sliding interval. -/
example : ∃ T : ℝ, 0 < T ∧ ContinuousOn exampleSlidingTrace (Set.Icc 0 T) := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  obtain ⟨hcont, -, -⟩ := hslide
  exact ⟨T, lt_trans h0 (lt_trans h1 h2), hcont⟩

/-- The tropical branches point strictly inward at time `0`. -/
example : ∃ T : ℝ, 0 < T ∧ 0 < exampleBranch true (exampleSlidingTrace 0) 0 ∧
    exampleBranch false (exampleSlidingTrace 0) 0 < 0 := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  have hT0 : (0:ℝ) < T := lt_trans h0 (lt_trans h1 h2)
  have h0T : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_lt hT0⟩
  exact ⟨T, hT0, hsign 0 h0T⟩

/-- The smooth trace starts inside the tracking tolerance. -/
example : ∃ t₀ : ℝ, 0 ≤ t₀ ∧
    ‖(fun i => Real.log (exampleSmoothTrace 0 i)) - exampleSlidingTrace 0‖ ≤ δ₀ := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  exact ⟨t₀, le_of_lt h0, htrack 0 ⟨le_rfl, le_of_lt h0⟩⟩

/-- At time `0` the log smooth trace and the sliding trace agree in the first component. -/
example : ((fun i => Real.log (exampleSmoothTrace 0 i)) - exampleSlidingTrace 0) 0 = 0 := by
  simp only [Pi.sub_apply]
  have e0 : exampleSmoothTrace 0 0 = 1 := by
    have r : exampleSmoothTrace 0 0 = 1 + 0 / 4 := rfl
    rw [r]
    norm_num
  have s0 : exampleSlidingTrace 0 0 = 0 := rfl
  rw [e0, s0, sub_zero]
  exact Real.log_one

/-- The departure time leaves the origin at positive distance. -/
example : ∃ τ : ℝ,
    0 < ‖(fun i => Real.log (exampleSmoothTrace τ i)) - exampleSlidingTrace τ‖ := by
  obtain ⟨-, -, -, hex⟩ :=
    binomial_qss_sliding_and_converse_failure s₁ s₁_pos₁ s₁_pos₂ s₁_ne s₁_ν s₁_b s₁_γ
  obtain ⟨t₀, τ, T, h0, h1, h2, h3, hdom, hode, hslide, hsign, htrack, hdepart⟩ :=
    hex δ₀ δ₀_mem
  exact ⟨τ, lt_trans δ₀_pos hdepart⟩

end DomainsTest.Biology.QuasiSteadyStateSlidingModes
