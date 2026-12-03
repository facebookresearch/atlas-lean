/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NextGenerationOperator
import Mathlib.Tactic.NormNum

/-!
# Tests for next-generation operators

Compute the integral and the radius separately on a one-point space, including a positive value
and the zero-measure case. Also check that the positive example satisfies the separable-kernel
hypotheses. For supercritical growth, compute the growth factor and the orbit norms independently.
For subcritical decay, apply `tendsto_norm_pow_apply_zero` to a nonzero contraction `(1 / 2) • 1`
on the one-point space, to `0`, and on the zero-measure space. For ideal irreducibility, verify
that every operator on the one-point Dirac space is ideal-irreducible and that the identity on a
two-point charged space is not.
-/

open Filter MeasureTheory Topology
open WantedExt.Biology.Epidemiology.NextGenerationOperatorWanted
open Domains.Biology.Epidemiology.NextGenerationOperator

private abbrev Point := PUnit.{1}

local notation "μ₁" => Measure.dirac (PUnit.unit : Point)
local notation "E" => Lp ℝ 1 μ₁
local notation "K₁" => (3 : ℝ) • (1 : E →L[ℝ] E)

private theorem onePoint_nontrivial : Nontrivial E := by
  let h : MemLp (fun _ : Point => (1 : ℝ)) 1 μ₁ := memLp_const 1
  refine ⟨⟨h.toLp _, 0, ?_⟩⟩
  intro heq
  have he : (fun _ : Point => (1 : ℝ)) =ᵐ[μ₁] 0 :=
    h.coeFn_toLp.symm.trans (heq ▸ Lp.coeFn_zero ℝ 1 μ₁)
  simp [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at he

-- Independent computation of the integral for `a = 3`, `b = 1/2`, `S = 2`.
private theorem onePoint_integral : (∫ _ : Point, (1 / 2 : ℝ) * 2 * 3 ∂μ₁) = 3 := by
  rw [integral_dirac]
  norm_num

-- Compute the radius of `3 • 1` without the separable-kernel theorem.
example : gelfandRadius (K₁) = 3 := by
  let : Nontrivial E := onePoint_nontrivial
  rw [gelfandRadius_smul, gelfandRadius_one]
  norm_num

-- With zero measure both sides vanish, including on the subsingleton `L¹` space.
local notation "E₀" => Lp ℝ 1 (0 : Measure Point)

example : gelfandRadius (0 : E₀ →L[ℝ] E₀) =
    ∫ _ : Point, (1 / 2 : ℝ) * 2 * 3 ∂(0 : Measure Point) := by
  simp

-- Client example: verify the separable action for every input, then apply the public theorem.
private theorem onePoint_growth_eq_integral :
    generationGrowth (K₁) = ∫ _ : Point, (1 / 2 : ℝ) * 2 * 3 ∂μ₁ := by
  refine generationGrowth_eq_integral_of_separable (μ := μ₁)
    (fun _ => 3) (fun _ => 1 / 2) (fun _ => 2)
    measurable_const measurable_const measurable_const (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (memLp_const _) (integrable_const _) (K₁) ?_
  intro φ
  have h := Lp.coeFn_smul (3 : ℝ) φ
  rw [ae_dirac_eq] at h ⊢
  simp only [Filter.EventuallyEq, Filter.eventually_pure, smul_apply,
    one_apply_eq_self, Pi.smul_apply, smul_eq_mul, integral_dirac] at h ⊢
  rw [h, ← mul_assoc]
  norm_num

private theorem onePoint_growth : generationGrowth (K₁) = 3 :=
  onePoint_growth_eq_integral.trans onePoint_integral

private noncomputable def unitInfection : E :=
  (memLp_const (μ := μ₁) (p := 1) (1 : ℝ)).toLp (fun _ : Point => 1)

-- The constant-one input is nonnegative and has norm one for the unit Dirac measure.
private theorem unitInfection_nonneg : 0 ≤ unitInfection := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μ₁) (p := 1) (1 : ℝ))] with x hx
  exact hx.ge.trans' zero_le_one

private theorem norm_unitInfection : ‖unitInfection‖ = 1 := by
  unfold unitInfection
  rw [Lp.norm_toLp, eLpNorm_const _ one_ne_zero (by simp)]
  simp

-- Compute the orbit via powers of the scaled identity, rather than the supercritical theorem.
private theorem onePoint_orbit_norm (m : ℕ) : ‖(K₁ ^ m) unitInfection‖ = (3 : ℝ) ^ m := by
  rw [← Algebra.algebraMap_eq_smul_one, ← map_pow, ContinuousLinearMap.algebraMap_apply,
    norm_smul, norm_unitInfection, mul_one, Real.norm_of_nonneg (pow_nonneg (by norm_num) _)]

example : ∃ φ : E, 0 ≤ φ ∧ ¬ BddAbove (Set.range fun m : ℕ => ‖(K₁ ^ m) φ‖) := by
  refine ⟨unitInfection, unitInfection_nonneg, ?_⟩
  rintro ⟨C, hC⟩
  have h := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 3 by norm_num)) (C + 1)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp h
  have hbound := hC (Set.mem_range_self m)
  rw [onePoint_orbit_norm] at hbound
  exact (not_le_of_gt (lt_add_one C)) ((hm m le_rfl).trans hbound)

-- Client: the computed integral supplies the strict growth threshold in the public theorem.
example : ∃ φ : E, 0 ≤ φ ∧ ¬ BddAbove (Set.range fun m : ℕ => ‖(K₁ ^ m) φ‖) := by
  refine exists_nonneg_unbounded_of_one_lt (K₁) ((isPositive_iff_monotone _).mpr ?_) ?_
  · intro x y hxy
    simp only [smul_apply, one_apply_eq_self, ← Lp.coeFn_le] at hxy ⊢
    filter_upwards [hxy, Lp.coeFn_smul (3 : ℝ) x, Lp.coeFn_smul (3 : ℝ) y] with t ht hx hy
    rw [hx, hy, Pi.smul_apply, Pi.smul_apply]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  · rw [onePoint_growth]
    norm_num

-- Subcritical decay for a nonzero contraction `(1 / 2) • 1` on a nonzero distribution.
local notation "K_half" => (1 / 2 : ℝ) • (1 : E →L[ℝ] E)

example : Tendsto (fun m : ℕ => ‖(K_half ^ m) unitInfection‖) atTop (𝓝 0) := by
  let : Nontrivial E := onePoint_nontrivial
  apply tendsto_norm_pow_apply_zero K_half _ unitInfection
  change gelfandRadius K_half < 1
  rw [gelfandRadius_smul, gelfandRadius_one]
  norm_num

-- Subcritical decay edge case: zero initial infection on the same nonzero operator.
example : Tendsto (fun m : ℕ => ‖(K_half ^ m) (0 : E)‖) atTop (𝓝 0) := by
  let : Nontrivial E := onePoint_nontrivial
  apply tendsto_norm_pow_apply_zero K_half _ 0
  change gelfandRadius K_half < 1
  rw [gelfandRadius_smul, gelfandRadius_one]
  norm_num

-- Subcritical decay for the zero operator on any measure space (including `m = 0` nonzero input).
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (φ : Lp ℝ 1 μ) :
    Tendsto (fun m : ℕ => ‖((0 : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) ^ m) φ‖) atTop (𝓝 0) := by
  apply tendsto_norm_pow_apply_zero 0 _ φ
  change gelfandRadius (0 : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) < 1
  simp

-- Subcritical decay on the zero-measure subsingleton `L¹` space.
example (φ : E₀) : Tendsto (fun m : ℕ => ‖((0 : E₀ →L[ℝ] E₀) ^ m) φ‖) atTop (𝓝 0) := by
  apply tendsto_norm_pow_apply_zero 0 _ φ
  change gelfandRadius (0 : E₀ →L[ℝ] E₀) < 1
  simp

-- Ideal irreducibility: every operator on the one-point Dirac space is vacuously ideal-irreducible.
example (K : E →L[ℝ] E) : IsIdealIrreducible K := by
  intro S _ hS hSc
  exfalso
  by_cases hu : PUnit.unit ∈ S
  · have hzero : μ₁ Sᶜ = 0 := by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hu]
    exact lt_irrefl 0 (hzero ▸ hSc)
  · have hzero : μ₁ S = 0 := by simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hu]
    exact lt_irrefl 0 (hzero ▸ hS)

-- Ideal irreducibility counterexample: the identity on a two-point space with both points charged
-- is not ideal-irreducible (the ideal of functions vanishing off `{false}` is invariant).
local notation "μ₂" => Measure.dirac false + Measure.dirac true

example : ¬ IsIdealIrreducible (1 : Lp ℝ 1 μ₂ →L[ℝ] Lp ℝ 1 μ₂) := by
  intro hirr
  have hS : 0 < μ₂ ({false} : Set Bool) := by
    simp [add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have hSc : 0 < μ₂ ({false} : Set Bool)ᶜ := by
    simp [add_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  obtain ⟨φ, hφ0, hφ1⟩ := hirr {false} MeasurableSet.of_discrete hS hSc
  exact hφ1 hφ0
