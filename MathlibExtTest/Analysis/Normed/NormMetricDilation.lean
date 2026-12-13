/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.NormMetricDilation
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational

open Set NormMetricDilation

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.1, p. 31, https://www.jirka.org/ra/.
-- Starting with a definite seminorm, construct a metric with the prescribed distances.
example {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E)
    (hp : ∀ x, p x = 0 → x = 0) : ∃ m : MetricSpace E, ∀ x y, m.dist x y = p (x - y) := by
  let q : AddGroupNorm E := ⟨p.toAddGroupSeminorm, hp⟩
  let m := q.toNormedAddCommGroup
  refine ⟨m.toMetricSpace, fun x y => ?_⟩
  exact @dist_eq_norm E m.toSeminormedAddCommGroup x y

-- A genuine metric forces the representing seminorm to be definite, without assuming the
-- metric topology agrees with a pre-existing real vector space topology.
example {E : Type*} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
    (h : ∀ x y v : E, dist (x + v) (y + v) = dist x y)
    (hg : ∀ x : E, 2 * dist x 0 ≤ dist ((2 : ℝ) • x) 0)
    (hb : ∀ x : E, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, dist (t • x) 0 ≤ M) :
    ∃ q : Seminorm ℝ E, (∀ x y, dist x y = q (x - y)) ∧ ∀ x, q x = 0 ↔ x = 0 := by
  obtain ⟨q, hq, -⟩ := (pseudometric_iff h (by norm_num : (1 : ℝ) < 2)).mpr ⟨hg, hb⟩
  refine ⟨q, hq, fun x => ?_⟩
  have hx : dist x 0 = q x := by simpa only [sub_zero] using hq x 0
  rw [← hx, dist_eq_zero]

-- Boundedness alone does not suffice: the discrete length is globally bounded and fails doubling.
example : (∀ x : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, (1 : AddGroupSeminorm ℝ) (t • x) ≤ 1) ∧
    ¬ (∃! q : Seminorm ℝ ℝ, ∀ x, q x = (1 : AddGroupSeminorm ℝ) x) := by
  refine ⟨fun x t _ => by simp [AddGroupSeminorm.apply_one]; split_ifs <;> norm_num, ?_⟩
  intro h; have hn := ((seminorm_iff _ (by norm_num : (1 : ℝ) < 2)).mp h).1 1
  norm_num [AddGroupSeminorm.apply_one, smul_eq_mul] at hn

-- Doubling alone does not suffice either. A rational-linear functional separates √2 from the
-- rational span of 1. Its absolute value doubles exactly but is unbounded on some unit segment.
example : ∃ p : AddGroupSeminorm ℝ, (∀ x : ℝ, p ((2 : ℝ) • x) = 2 * p x) ∧
    ¬ (∀ x : ℝ, ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, p (t • x) ≤ M) := by
  let S : Submodule ℚ ℝ := ℚ ∙ (1 : ℝ)
  have hn : Real.sqrt 2 ∉ S := by
    intro h; obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two.ne_rat q (by simpa [Rat.smul_def] using hq.symm)
  obtain ⟨g, hs, hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let p := (normSeminorm ℚ ℚ).toAddGroupSeminorm.comp g.toAddMonoidHom
  have hp (x : ℝ) : p x = ‖g x‖ := rfl
  have hg (x : ℝ) : p ((2 : ℝ) • x) = 2 * p x := by
    rw [hp, hp, two_smul, map_add, ← two_smul ℚ, norm_smul, ← Rat.norm_cast_real (2 : ℚ)]
    norm_num
  refine ⟨p, hg, fun hb => ?_⟩
  obtain ⟨q, hq, -⟩ := (seminorm_iff p (by norm_num : (1 : ℝ) < 2)).mpr
    ⟨fun x => (hg x).ge, hb⟩
  have h1 : q 1 = 0 := by
    rw [hq, hp, LinearMap.mem_ker.mp (hk (Submodule.mem_span_singleton_self (1 : ℝ))), norm_zero]
  have hzero : q (Real.sqrt 2) = 0 := calc
    _ = q (Real.sqrt 2 • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = 0 := by rw [map_smul_eq_mul, h1, mul_zero]
  rw [hq, hp, norm_eq_zero] at hzero; exact hs hzero
