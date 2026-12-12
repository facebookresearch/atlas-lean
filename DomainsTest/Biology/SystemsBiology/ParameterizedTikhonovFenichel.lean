/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ParameterizedTikhonovFenichel

/-! # Tests of the parameterized reduction on a tilted fast fiber -/

@[expose] public section

open ContinuousLinearMap TikhonovFenichel
open scoped Topology ContDiff

private noncomputable def chart : ℝ →L[ℝ] ℝ × ℝ := inl ℝ ℝ ℝ
private noncomputable def fast : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (-(ContinuousLinearMap.id ℝ ℝ))
private noncomputable def constraint : ℝ × ℝ →L[ℝ] ℝ := snd ℝ ℝ ℝ

-- The fast Jacobian has negative eigenvalue -1, not an orthogonal fast fiber.
private theorem regular (v : ℝ) : RegularAt chart (fun _ => fast) constraint v := by
  have hj : fderiv ℝ (fun x => fast (constraint x)) (chart v) = fast ∘L constraint :=
    (fast.hasFDerivAt.comp (chart v) constraint.hasFDerivAt).fderiv
  refine ⟨by simp, chart.contDiff.contDiffAt, contDiffAt_const, constraint.contDiff.contDiffAt,
    Filter.Eventually.of_forall fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [chart.fderiv]; exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ _ h => congrArg Prod.fst h
  · rw [constraint.fderiv]; exact fun y => ⟨(0,y), rfl⟩
  · rw [hj]
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ hx ⟨y, rfl⟩
      change fast (-y.2) = 0 at hx
      have hy := congrArg Prod.fst hx
      change -y.2 = 0 at hy
      change fast y.2 = 0
      rw [neg_eq_zero.mp hy, map_zero]
    · rw [codisjoint_iff_le_sup]
      intro x _
      apply Submodule.mem_sup.mpr
      refine ⟨(x.1 + x.2, 0), ?_, fast (-x.2), ⟨(0, -x.2), rfl⟩, ?_⟩
      · change fast 0 = 0; exact map_zero _
      · apply Prod.ext <;> simp [fast]

example (v : ℝ) : coordinateMap chart (fun _ => fast) v (3, 7) = 10 := by
  have hc := (parameterizedReductionFormula (regular v)).2.2.2.2.2.2.1
  have he := (hc (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ)).mpr (by
    rw [chart.fderiv]
    constructor <;> apply ContinuousLinearMap.ext <;> intro t <;> simp [chart, fast])
  rw [← he]; norm_num

example (v : ℝ) : slowProjection (fun _ => fast) constraint (chart v) (3, 7) = (10, 0) := by
  have hf := (parameterizedReductionFormula (regular v)).2.2.2.2.1
  have hc := (parameterizedReductionFormula (regular v)).2.2.2.2.2.2.1
  have he := (hc (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ)).mpr (by
    rw [chart.fderiv]
    constructor <;> apply ContinuousLinearMap.ext <;> intro t <;> simp [chart, fast])
  rw [← hf, ← he, chart.fderiv]
  apply Prod.ext <;> norm_num [chart]
