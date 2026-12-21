/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.ContractibleTotalLoopSpace
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

/-! # Reading the two inverse maps on actual paths -/

open Topology FiberLoop ContinuousMap Set
open scoped unitInterval
noncomputable section
namespace ContractibleTotalTest

-- Both sorts of regularity fail: the center moves during contraction, and lifting
-- a constant base loop from the center moves a full unit in the horizontal direction.
private abbrev plane := ℝ × ℝ
private abbrev p : C(plane, ℝ) := .snd
private def crooked : (.id plane : C(plane, plane)).Homotopy (.const plane 0) where
  toFun z := ((1 - z.1.val) * z.2.1, (1 - z.1.val) * z.2.2 + z.1.val * (1 - z.1.val))
  continuous_toFun := by fun_prop
  map_zero_left := by intro x; ext <;> simp
  map_one_left := by intro x; ext <;> simp

private def drift : C(I × LiftInput p, plane) := ⟨fun z ↦ (z.2.val.1.1 + z.1.val, z.2.val.2 z.1),
  ((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
    (continuous_subtype_val.comp continuous_fst)).prodMk (continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst))⟩
private theorem initial (z : LiftInput p) : drift (0, z) = z.val.1 := Prod.ext (add_zero _) z.2
private theorem projects (t : I) (z : LiftInput p) : p (drift (t, z)) = z.val.2 t := rfl
private abbrev e := contractionEquiv crooked p drift initial projects

example : (e.invFun (Path.refl (p 0))).val = ((1 : ℝ), 0) := by
  rw [contractionEquiv_inverse]; apply Prod.ext <;> norm_num [drift, p]

example (x : p ⁻¹' {p 0}) :
    e x (⟨1 / 2, by norm_num, by norm_num⟩ : I) = 1 / 4 := by
  rw [contractionEquiv_apply]; have hx : x.val.2 = 0 := x.2
  change (1 - 1 / 2) * x.val.2 + 1 / 2 * (1 - 1 / 2) = (1 / 4 : ℝ); rw [hx]; norm_num

-- Unique lifting, by contrast, recovers the signed endpoint of a specified real path.
private abbrev wrap : C(ℝ, AddCircle (1 : ℝ)) := ⟨(↑), (AddCircle.isCoveringMap_coe 1).continuous⟩
private def shrink : (.id ℝ : C(ℝ, ℝ)).Homotopy (.const ℝ 0) where
  toFun z := (1 - z.1.val) * z.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp
private def line : C(I, ℝ) := ⟨fun t ↦ -3 * t.val, by fun_prop⟩
private def turn : Path (wrap 0) (wrap 0) :=
  ⟨wrap.comp line, by change ((-3 * (0 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0; simp,
    by change ((-3 * (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
       exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨-3, by norm_num⟩⟩

example : ((coveringEquiv shrink wrap 0 (AddCircle.isCoveringMap_coe 1)).invFun turn).val = -3 := by
  rw [coveringEquiv_inverse]
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_eq_apply_one (γ := turn)
    (e := ⟨(0 : ℝ), rfl⟩) (Γ := line) rfl (by simp [line])
  exact h.trans (by norm_num [line])

-- The same circle through `exists_trackEquiv`, which fixes orientation. The inverse lifts the
-- reversed loop from the centre, so the winding `-3` loop `turn` is sent to `+3`; the forward
-- track of the fibre point `1` is `t ↦ wrap (1 - t)`, which is `wrap (3 / 4)` at time `1 / 4`.
private def upLine : C(I, ℝ) := ⟨fun t ↦ 3 * t.val, by fun_prop⟩

private theorem wrap_one : (1 : ℝ) ∈ wrap ⁻¹' {wrap 0} :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by norm_num⟩

example : ∃ e : (wrap ⁻¹' {wrap 0}) ≃ₕ Path (wrap 0) (wrap 0),
    (e.invFun turn).val = 3 ∧
      e ⟨1, wrap_one⟩ (⟨1 / 4, by norm_num, by norm_num⟩ : I) = wrap (3 / 4) := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨e, he, hinv⟩ := exists_trackEquiv shrink wrap fun X _ g H h0 ↦
    ⟨cov.liftHomotopy H g h0, cov.liftHomotopy_zero H g h0,
      fun z ↦ congr_fun (cov.liftHomotopy_lifts H g h0) z⟩
  refine ⟨e, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hinv turn
    have h1 := cov.monodromy_eq_apply_one (γ := turn.symm) (e := ⟨(0 : ℝ), rfl⟩)
      (Γ := q.toContinuousMap) (funext hq) q.source
    have h2 := cov.monodromy_eq_apply_one (γ := turn.symm) (e := ⟨(0 : ℝ), rfl⟩)
      (Γ := upLine) (by
        funext t
        change ((3 * t.val : ℝ) : AddCircle (1 : ℝ)) = ((-3 * (1 - t.val) : ℝ) : AddCircle (1 : ℝ))
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨3, by norm_num; ring⟩) (by simp [upLine])
    have h3 : q 1 = (e.invFun turn).val := q.target
    rw [← h3]
    change ((q.toContinuousMap 1 : ℝ)) = 3
    rw [← h1, h2]; norm_num [upLine]
  · rw [he]; change wrap ((1 - 1 / 4) * 1) = wrap (3 / 4); norm_num

end ContractibleTotalTest
