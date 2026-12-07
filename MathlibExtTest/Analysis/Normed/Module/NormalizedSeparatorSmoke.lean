/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Module.DualDistanceFormula
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

noncomputable section

namespace NormalizedSeparatorSmoke

open MathlibExt.Analysis.Normed.Module.DualDistanceFormula
open scoped ENNReal

-- Finite-support vectors in stock lp2 carry the inherited norm. This space is incomplete.
private abbrev Seq (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 2

private def finiteSupport (𝕜 : Type*) [RCLike 𝕜] : Submodule 𝕜 (Seq 𝕜) :=
  Submodule.span 𝕜 (Set.range fun n : ℕ => lp.single (E := fun _ : ℕ => 𝕜) 2 n 1)

private abbrev Space (𝕜 : Type*) [RCLike 𝕜] := finiteSupport 𝕜

private def basisVector (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Space 𝕜 :=
  ⟨lp.single (E := fun _ : ℕ => 𝕜) 2 n 1, Submodule.subset_span ⟨n, rfl⟩⟩

private def coordinate (𝕜 : Type*) [RCLike 𝕜] : Space 𝕜 →L[𝕜] 𝕜 :=
  (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 0).comp (finiteSupport 𝕜).subtypeL

private abbrev Hyperplane (𝕜 : Type*) [RCLike 𝕜] :=
  (coordinate 𝕜).toLinearMap.ker

private theorem coordinate_basis_zero (𝕜 : Type*) [RCLike 𝕜] :
    coordinate 𝕜 (basisVector 𝕜 0) = 1 := by
  change lp.single (E := fun _ : ℕ => 𝕜) 2 0 1 0 = 1
  exact lp.single_apply_self 2 0 1

private theorem coordinate_basis_one (𝕜 : Type*) [RCLike 𝕜] :
    coordinate 𝕜 (basisVector 𝕜 1) = 0 := by
  change lp.single (E := fun _ : ℕ => 𝕜) 2 1 1 0 = 0
  exact lp.single_apply_ne 2 1 1 (by decide : (0 : ℕ) ≠ 1)

private theorem basis_norm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖basisVector 𝕜 n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜)‖ = 1
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

private theorem coordinate_point (𝕜 : Type*) [RCLike 𝕜] (c : 𝕜) :
    coordinate 𝕜 (c • basisVector 𝕜 0) = c := by
  rw [map_smul, coordinate_basis_zero, smul_eq_mul, mul_one]

private theorem closed_hyperplane (𝕜 : Type*) [RCLike 𝕜] :
    IsClosed (Hyperplane 𝕜 : Set (Space 𝕜)) := by
  change IsClosed ((coordinate 𝕜) ⁻¹' ({0} : Set 𝕜))
  exact isClosed_singleton.preimage (coordinate 𝕜).continuous

private theorem point_not_mem (𝕜 : Type*) [RCLike 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    c • basisVector 𝕜 0 ∉ Hyperplane 𝕜 := by
  intro hx
  have h : coordinate 𝕜 (c • basisVector 𝕜 0) = 0 := hx
  rw [coordinate_point] at h
  exact hc h

-- The actual quotient distance is computed from the coordinate bound and the zero vector.
private theorem point_distance (𝕜 : Type*) [RCLike 𝕜] (c : 𝕜) :
    Metric.infDist (c • basisVector 𝕜 0) (Hyperplane 𝕜 : Set (Space 𝕜)) = ‖c‖ := by
  apply le_antisymm
  · have hu := Metric.infDist_le_dist_of_mem
      (x := c • basisVector 𝕜 0) (Hyperplane 𝕜).zero_mem
    simpa only [dist_zero_right, norm_smul, basis_norm, mul_one] using hu
  · refine (Metric.le_infDist ⟨0, (Hyperplane 𝕜).zero_mem⟩).mpr ?_
    intro y hy
    have hy0 : coordinate 𝕜 y = 0 := hy
    have hv : coordinate 𝕜 (c • basisVector 𝕜 0 - y) = c := by
      rw [map_sub, coordinate_point, hy0, sub_zero]
    have hb := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (((c • basisVector 𝕜 0 - y : Space 𝕜) : Seq 𝕜)) 0
    change ‖coordinate 𝕜 (c • basisVector 𝕜 0 - y)‖ ≤ ‖c • basisVector 𝕜 0 - y‖ at hb
    rw [hv] at hb
    simpa only [dist_eq_norm] using hb

private theorem point_separator (𝕜 : Type*) [RCLike 𝕜] (c : 𝕜) (hc : c ≠ 0) :
    ∃ f : Space 𝕜 →L[𝕜] 𝕜, f (c • basisVector 𝕜 0) = 1 ∧
      f (basisVector 𝕜 1) = 0 ∧ ‖f‖ = ‖c‖⁻¹ := by
  obtain ⟨f, hvan, hpoint, hnorm⟩ :=
    exists_annihilating_apply_eq_one_norm_eq_inv_infDist
        (Hyperplane 𝕜) (closed_hyperplane 𝕜) (point_not_mem 𝕜 c hc)
  refine ⟨f, hpoint, hvan (basisVector 𝕜 1) ?_, ?_⟩
  · change coordinate 𝕜 (basisVector 𝕜 1) = 0
    exact coordinate_basis_one 𝕜
  · simpa only [point_distance] using hnorm

example : ∃ f : Space ℝ →L[ℝ] ℝ,
    f ((2 : ℝ) • basisVector ℝ 0) = 1 ∧ f (basisVector ℝ 0) = 1 / 2 ∧
    f (basisVector ℝ 1) = 0 ∧ ‖f‖ = 1 / 2 := by
  obtain ⟨f, hp, h1, hn⟩ := point_separator ℝ 2 (by norm_num)
  refine ⟨f, hp, ?_, h1, ?_⟩
  · have hs : (2 : ℝ) * f (basisVector ℝ 0) = 1 := by
      simpa only [map_smul, smul_eq_mul] using hp
    linarith
  · norm_num at hn
    exact hn

example : ∃ f : Space ℂ →L[ℂ] ℂ,
    f ((2 * Complex.I) • basisVector ℂ 0) = 1 ∧
    f (basisVector ℂ 0) = -Complex.I / 2 ∧ f (basisVector ℂ 1) = 0 ∧ ‖f‖ = 1 / 2 := by
  have hc : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  obtain ⟨f, hp, h1, hn⟩ := point_separator ℂ (2 * Complex.I) hc
  refine ⟨f, hp, ?_, h1, ?_⟩
  · have hs : (2 * Complex.I) * f (basisVector ℂ 0) = 1 := by
      simpa only [map_smul, smul_eq_mul] using hp
    apply mul_left_cancel₀ hc
    rw [hs]
    norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  · norm_num [norm_mul] at hn
    exact hn

-- The outside-point hypothesis rules out the zero-distance boundary on this same genuine space.
example : ¬ ∃ f : Space ℝ →L[ℝ] ℝ,
    (∀ y ∈ Hyperplane ℝ, f y = 0) ∧ f (0 : Space ℝ) = 1 := by
  rintro ⟨f, hvan, hzero⟩
  have hz := hvan 0 (Hyperplane ℝ).zero_mem
  exact zero_ne_one (hz.symm.trans hzero)

end NormalizedSeparatorSmoke
