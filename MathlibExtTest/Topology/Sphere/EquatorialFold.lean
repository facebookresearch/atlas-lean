/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.EquatorialFold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

open AlgebraicTopology.SphereFold Metric Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace SphereFoldTest

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev S := sphere (0 : V) 1
private def axis (i : Fin 3) : S := ⟨EuclideanSpace.single i 1, by simp⟩
private def south : S := ⟨EuclideanSpace.single 2 (-1), by simp⟩
private abbrev p := axis 2
private abbrev q := axis 0
private abbrev F := fold p q (by simp)

private lemma nonpole : F p ≠ q := by
  intro h
  have hh := (fold_eq_pole_iff p q (by simp) p).mp h
  norm_num [axis, real_inner_self_eq_norm_sq] at hh

-- With normal e₂ but target pole e₀, both e₀ and e₁ are sent to e₀. The normal is not.
example : F (axis 0) = q ∧ F (axis 1) = q ∧ F p ≠ q := by
  refine ⟨(fold_eq_pole_iff _ _ _ _).mpr ?_, (fold_eq_pole_iff _ _ _ _).mpr ?_, nonpole⟩ <;>
    norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

-- The two polar directions give the same nonexceptional image and exhaust its fiber.
example : F south = F p ∧ F ⁻¹' {F p} = ({p, south} : Set S) ∧ (F ⁻¹' {F p}).ncard = 2 := by
  have hm : mirror p p = south := by
    apply Subtype.ext
    change (ℝ ∙ (p : V))ᗮ.reflection p.val = _
    rw [reflection_apply, starProjection_orthogonalComplement_singleton_eq_zero]
    simp [axis, south, ← PiLp.single_neg]
  obtain ⟨hneq, hset⟩ := fiber_off_pole p q (by simp) p nonpole
  change F ⁻¹' {F p} = _ at hset
  rw [hm] at hneq hset
  have hmem : south ∈ F ⁻¹' {F p} := hset ▸ (by simp : south ∈ ({p, south} : Set S))
  exact ⟨hmem, hset, hset ▸ Set.ncard_pair hneq.symm⟩

-- A 3-4-5 triangle tests the positive (rather than negative) square root in the inverse chart.
example : ∃ x : S, x.val 0 = (3/5 : ℝ) ∧ x.val 2 = (4/5 : ℝ) := by
  let y : (ℝ ∙ (p : V))ᗮ := ⟨EuclideanSpace.single 0 (3 / 5), by
    rw [mem_orthogonal_singleton_iff_inner_right]
    norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]⟩
  have hy : ‖y‖ = (3/5 : ℝ) := by
    change ‖EuclideanSpace.single (0 : Fin 3) (3/5 : ℝ)‖ = _; norm_num
  let b : closedBall (0 : (ℝ ∙ (p : V))ᗮ) 1 :=
    ⟨y, mem_closedBall_zero_iff.mpr (by rw [hy]; norm_num)⟩
  refine ⟨((hemisphereDisk p).symm b).val, ?_⟩
  rw [hemisphereDisk_symm_val]
  change (y.val + Real.sqrt (1 - ‖y‖ ^ 2) • p.val) 0 = _ ∧
    (y.val + Real.sqrt (1 - ‖y‖ ^ 2) • p.val) 2 = _
  rw [hy, show Real.sqrt (1 - (3/5 : ℝ)^2) = 4/5 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
  norm_num [y, axis, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]

-- A moving target avoiding the exceptional value admits two lifts of the entire path at
-- once. The lifts never meet, not merely at the starting point.
example (γ : C(unitInterval, ↑({q}ᶜ : Set S))) : ∃ u v : C(unitInterval, S),
    ∀ t, F (u t) = (γ t).val ∧ F (v t) = (γ t).val ∧ u t ≠ v t := by
  obtain ⟨a, b, h⟩ := inverse_branches p q (by simp)
  exact ⟨a.comp γ, b.comp γ, fun t => ⟨(h (γ t)).1, (h (γ t)).2.1, (h (γ t)).2.2.1⟩⟩

end SphereFoldTest
