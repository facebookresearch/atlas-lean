/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.YeastFermentationPBE
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Boundary and consistency checks for the wine fermentation model -/

@[expose] public section

open YeastFermentation Set MeasureTheory
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

-- Starving oxygen uptake is zero; growth, in contrast, keeps its positive oxygen offset.
example (q : Parameters) (T N S m : ℝ) : q.growth 0 T N S 0 m = 0 ∧
    q.growth q.epsilon T N S 0 m = ((q.mu.1 : ℝ) * T - q.mu.2) * mmRate 1 q.kN N *
      mmRate 1 q.kS₁ S * q.epsilon.1 * m := by simp [Parameters.growth, mmRate]

-- At positive concentrations the two growth rates are distinct, and ethanol inhibits production.
example (q : Parameters) :
    let k : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
    let r := { q with
      mu := (2, 0)
      alcohol := (1, 0)
      inhibition := (1, 5)
      kN := k
      kS₁ := k
      kO := k
      kS := k
      epsilon := k }
    r.growth r.epsilon 3 1 1 1 4 = 9 ∧ r.growth 0 3 1 1 1 4 = 3 ∧
      r.ethanolRate 3 1 2 4 = 3 ∧ r.ethanolRate 3 1 0 4 = 6 := by
  norm_num [Parameters.growth, Parameters.ethanolRate, mmRate]

-- At the two breakpoints the division rate takes the outer branch values.
example (q : Parameters) : q.divisionRate q.transition = 0 ∧
    q.divisionRate q.division = q.gamma := by
  have h : (q.transition : ℝ) < q.division := q.lt_division
  simp [Parameters.divisionRate, not_le.mpr h]

-- No lower cutoff is needed to make ethanol mortality vanish exactly at tolerance.
example (q : Parameters) : q.ethanolDeath q.tolerance = 0 := by simp [Parameters.ethanolDeath]

-- (2.6) is not automatically normalized: an inactive parent has no daughter density at all.
example (q : Parameters) : (∫ x in (q.lo : ℝ)..q.hi, q.partition x q.transition) = 0 := by
  simp [Parameters.partition]

-- A sterile batch with nonzero substrate is an actual solution, not just a tuple of rates.
private def sterile : State := ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩

example (q : Parameters) (T : ℝ) (hμ : 0 ≤ (q.mu.1 : ℝ) * T - q.mu.2)
    (hβ : 0 ≤ (q.alcohol.1 : ℝ) * T - q.alcohol.2)
    (hK : 0 < (q.inhibition.2 : ℝ) - q.inhibition.1 * T) :
    IsSolution q sterile (fun _ ↦ T) (fun _ ↦ 0) 1 1 1 1 := by
  have hf (s : ℝ) : q.flux sterile (fun _ ↦ T) s = fun _ ↦ (0 : ℝ) := by
    funext m
    simp [Parameters.flux, sterile]
  constructor
  · exact zero_lt_one
  · simp [sterile, EqOn]
  · exact ⟨fun _ _ ↦ continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, continuousOn_const⟩
  · simp [sterile]
  · exact fun _ _ ↦ ⟨hμ, hβ, hK.le⟩
  · intro t _
    simpa [sterile] using hK
  · exact fun _ _ ↦ intervalIntegrable_const
  · intro t _
    rw [hf]
    exact continuousOn_const
  · simp [Parameters.flux, sterile]
  · intro t _ m _
    rw [hf]
    exact differentiableAt_const (𝕜 := ℝ) 0
  · intro t _ x _
    simpa [Parameters.divisions, sterile] using
      (intervalIntegrable_const (c := (0 : ℝ)) (μ := volume) (a := (q.lo : ℝ)) (b := q.hi))
  · intro t _ m _
    simp only [GrowthFragmentation.balanceRate, hf]
    simpa [Parameters.divisions, sterile] using hasDerivAt_const t (0 : ℝ)
  · intro t _
    simp [Parameters.flux, sterile, hasDerivAt_const]
  · intro t _
    simp [sterile, hasDerivAt_const]

-- The zero endpoint values are limits from the interior, not arbitrary boundary assignments.
open scoped Topology in
example {q : Parameters} {X : State} {T W₀ : ℝ → ℝ} {N₀ S₀ O₀ τ t : ℝ} {p : ℝ → ℝ → ℝ}
    (sol : IsSolution q X T W₀ N₀ S₀ O₀ τ p) (ht : t ∈ Icc 0 τ) :
    Filter.Tendsto (q.flux X T t) (𝓝[Ioo (q.lo : ℝ) q.hi] q.lo) (𝓝 0) ∧
      Filter.Tendsto (q.flux X T t) (𝓝[Ioo (q.lo : ℝ) q.hi] q.hi) (𝓝 0) := by
  have hab : (q.lo : ℝ) ≤ q.hi := q.lt_mass.le
  obtain ⟨ha, hb⟩ := sol.no_flux t ht
  have hc := sol.flux_cont t ht
  exact ⟨ha ▸ ((hc q.lo ⟨le_rfl, hab⟩).mono Ioo_subset_Icc_self).tendsto,
    hb ▸ ((hc q.hi ⟨hab, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto⟩

-- Totalized real division cannot turn a zero inhibition denominator into a solution.
example {q : Parameters} {X : State} {T W₀ : ℝ → ℝ} {N₀ S₀ O₀ τ t : ℝ} {p : ℝ → ℝ → ℝ}
    (ht : t ∈ Icc 0 τ) (hz : (q.inhibition.2 : ℝ) - q.inhibition.1 * T t + X.E t = 0) :
    ¬ IsSolution q X T W₀ N₀ S₀ O₀ τ p := fun sol ↦ (sol.inhibition_pos t ht).ne' hz

-- A parent of mass y in (0,1) has a uniform daughter on (0,y]. This is a supplied,
-- normalized, mass-conserving kernel; it is not the paper's raw Gaussian formula.
private noncomputable def uniformDaughter (x y : ℝ) : ℝ :=
  (Ioc 0 y).indicator (fun _ ↦ y⁻¹) x

private theorem uniformMoment {y : ℝ} (hy : y ∈ Ioo 0 1) (w : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, w x * uniformDaughter x y) = (∫ x in (0 : ℝ)..y, w x) * y⁻¹ := by
  have he : (fun x ↦ w x * uniformDaughter x y) =
      (Ioc 0 y).indicator (fun x ↦ w x * y⁻¹) := by
    funext x
    by_cases hx : x ∈ Ioc 0 y <;> simp [uniformDaughter, hx]
  have sub : Ioc 0 y ⊆ Ioc 0 1 := fun _ hx ↦ ⟨hx.1, hx.2.trans hy.2.le⟩
  rw [intervalIntegral.integral_of_le zero_le_one, he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr sub, ← intervalIntegral.integral_of_le hy.1.le,
    intervalIntegral.integral_mul_const]

private theorem uniformMoments {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (∫ x in (0 : ℝ)..1, uniformDaughter x y) = 1 ∧
      2 * (∫ x in (0 : ℝ)..1, x * uniformDaughter x y) = y := by
  constructor
  · simpa [intervalIntegral.integral_const, smul_eq_mul, hy.1.ne'] using
      uniformMoment hy (fun _ ↦ 1)
  · rw [uniformMoment hy (fun x ↦ x), integral_id]
    field_simp [hy.1.ne']
    ring

-- Every interior parent divides at unit rate. With W(y) = y the event integral is 1/2,
-- so neither kernel-moment cancellation is being tested on a zero division operator.
private noncomputable def active (q : Parameters) : Parameters := { q with
  lo := 0
  hi := 1
  lt_mass := zero_lt_one
  transition := 0
  division := 1
  lt_division := zero_lt_one
  gamma := 1
  delta := 0 }

-- A pole at an interior child mass cannot be hidden by totalization of the integral.
-- At t = 1/2, both W and Γ are one throughout the open parent-mass interval (0,1).
private def unitPopulation : State := { sterile with W := fun _ _ ↦ 1 }

example (q : Parameters) (T : ℝ → ℝ) :
    let c : ℝ := 1 / 2
    ¬ IntervalIntegrable (fun y ↦ (1 / (y - c)) * (active q).divisions unitPopulation c y)
        volume 0 1 ∧
      ¬ IsSolution (active q) unitPopulation T (fun _ ↦ 1) 1 1 1 1 (fun x y ↦ 1 / (y - x)) := by
  let c : ℝ := 1 / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 := by norm_num [c, mem_Ioo]
  have hdiv (y : ℝ) (hy : y ∈ Ioo 0 1) : (active q).divisions unitPopulation c y = 1 := by
    simp [Parameters.divisions, Parameters.divisionRate, active, unitPopulation, not_le.mpr hy.1,
      hy.2]
  have hbad : ¬ IntervalIntegrable (fun y ↦ (1 / (y - c)) * (active q).divisions unitPopulation c y)
      volume 0 1 := by
    intro h
    have he : EqOn (fun y ↦ (1 / (y - c)) * (active q).divisions unitPopulation c y)
        (fun y ↦ (y - c)⁻¹) (uIoo 0 1) := by
      rw [uIoo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro y hy
      simp [hdiv y hy, one_div]
    have hp := intervalIntegrable_sub_inv_iff.mp ((intervalIntegrable_congr_uIoo he).mp h)
    exact hp.elim zero_ne_one fun hn ↦ hn ((uIcc_of_le zero_le_one).symm ▸ Ioo_subset_Icc_self hc)
  exact ⟨hbad, fun sol ↦ hbad (sol.birth_integrable c hc c hc)⟩

private def snapshot : State := { sterile with W := fun _ y ↦ y }

private theorem activeDivisions (q : Parameters) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (active q).divisions snapshot 0 y = y := by
  simp [Parameters.divisions, Parameters.divisionRate, active, snapshot, not_le.mpr hy.1, hy.2]

private theorem divisionIntegral (q : Parameters) :
    (∫ y in (0 : ℝ)..1, (active q).divisions snapshot 0 y) = 1 / 2 := by
  have he := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one
    (f := (active q).divisions snapshot 0) (g := fun y ↦ y) (fun _ hy ↦ activeDivisions q hy)
  rw [he, integral_id]
  norm_num

example (q : Parameters) :
    let B := (active q).divisions snapshot 0
    (2 * (∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, uniformDaughter x y) * B y) -
        (∫ y in (0 : ℝ)..1, B y) = 1 / 2) ∧
      (2 * (∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, x * uniformDaughter x y) * B y) -
        (∫ y in (0 : ℝ)..1, y * B y) = 0) := by
  dsimp only
  constructor
  · have he := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) zero_le_one
      (f := fun y ↦ (∫ x in (0 : ℝ)..1, uniformDaughter x y) * (active q).divisions snapshot 0 y)
      (g := (active q).divisions snapshot 0) (fun y hy ↦ by simp [(uniformMoments hy).1])
    rw [he, divisionIntegral]
    norm_num
  · rw [← intervalIntegral.integral_const_mul, sub_eq_zero]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro y hy
    change 2 * ((∫ x in (0 : ℝ)..1, x * uniformDaughter x y) * _) = y * _
    rw [← mul_assoc, (uniformMoments hy).2]

-- Both general theorems accept this kernel. The moment premises are proved, not postulated.
example (q : Parameters) {X : State} {T W₀ : ℝ → ℝ} {N₀ S₀ O₀ τ t : ℝ}
    (sol : IsSolution (active q) X T W₀ N₀ S₀ O₀ τ uniformDaughter) (ht : t ∈ Ioo 0 τ)
    (r₀ : GrowthFragmentation.MomentRegularAt 0 1 t (fun _ ↦ 1) ((active q).flux X T t)
      ((active q).divisions X t) uniformDaughter X.W)
    (r₁ : GrowthFragmentation.MomentRegularAt 0 1 t id ((active q).flux X T t)
      ((active q).divisions X t) uniformDaughter X.W) :
    let d := (active q).ethanolDeath (X.E t) + (active q).naturalDeath
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, X.W s x)
        ((∫ x in (0 : ℝ)..1, (active q).divisions X t x) - d * ∫ x in (0 : ℝ)..1, X.W t x) t ∧
      HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, x * X.W s x)
        ((∫ x in (0 : ℝ)..1, (active q).flux X T t x) - d * ∫ x in (0 : ℝ)..1, x * X.W t x) t :=
  ⟨sol.hasDerivAt_cellNumber ht r₀ (fun _ hy _ ↦ (uniformMoments hy).1),
    sol.hasDerivAt_totalBiomass ht r₁ (fun _ hy _ ↦ (uniformMoments hy).2)⟩
