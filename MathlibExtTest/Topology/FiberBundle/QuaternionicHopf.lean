/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.QuaternionicHopf

/-! # Ordered quaternionic clutching and the two pole fibers -/

open QuaternionicHopf Quaternion Metric Set
noncomputable section
namespace HopfTest
local notation "Q" => ℍ[ℝ]
private def iQ : Fiber := ⟨(⟨0, 1, 0, 0⟩ : Q), mem_sphere_zero_iff_norm.mpr (by
  rw [norm_eq_sqrt_real_inner, inner_self, normSq_def']; norm_num)⟩
private def jQ : Fiber := ⟨(⟨0, 0, 1, 0⟩ : Q), mem_sphere_zero_iff_norm.mpr (by
  rw [norm_eq_sqrt_real_inner, inner_self, normSq_def']; norm_num)⟩

-- Half-size coordinates put a unit quaternion u at (u/2,1/2) on the equator.
private def equator (u : Fiber) : Base := ⟨((1 / 2 : ℝ) • u.val, 1 / 2), by
  change normSq ((1 / 2 : ℝ) • u.val) = 1 / 2 * (1 - 1 / 2)
  rw [normSq_smul, normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp u.2]; norm_num⟩
private lemma equator_transition (u : Fiber) :
    let b := equator u
    let n := north ⟨b, show (0 : ℝ) < 1 / 2 by norm_num⟩
    let s := south ⟨b, show (1 / 2 : ℝ) < 1 by norm_num⟩
    ∃ h : projection n = projection s, phase n s h = u := by
  intro b n s
  have hn : 0 < b.val.2 := by change (0 : ℝ) < 1 / 2; norm_num
  have hs : b.val.2 < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  refine ⟨(projection_north ⟨b, hn⟩).trans (projection_south ⟨b, hs⟩).symm, Subtype.ext ?_⟩
  refine (transition b hn hs).trans ?_
  change ‖(1 / 2 : ℝ) • u.val‖⁻¹ • ((1 / 2 : ℝ) • u.val) = _
  rw [norm_smul, smul_smul, mem_sphere_zero_iff_norm.mp u.2]; norm_num

-- Southern fiber coordinate j at the equatorial point i becomes ij in the northern
-- chart. Multiplying on the other side would incorrectly give ji = -ij.
example : let b := equator iQ
    let n := north ⟨b, show (0 : ℝ) < 1 / 2 by norm_num⟩
    let s := south ⟨b, show (1 / 2 : ℝ) < 1 by norm_num⟩
    translate s jQ = translate n (iQ * jQ) ∧ translate s jQ ≠ translate n (jQ * iQ) := by
  intro b n s
  obtain ⟨h, hi⟩ := equator_transition iQ
  have hns : translate n iQ = s := hi ▸ translate_phase n s h
  have comp (x : Total) (u v : Fiber) : translate (translate x u) v = translate x (u * v) := by
    apply Subtype.ext; apply Prod.ext <;> exact mul_assoc ..
  have eq := (congrArg (fun z ↦ translate z jQ) hns.symm).trans (comp n iQ jQ)
  refine ⟨eq, fun bad ↦ ?_⟩
  obtain ⟨_, _, uniq⟩ := (projection_eq_iff n (translate s jQ)).mp
    (eq ▸ (projection_translate n (iQ * jQ)).symm)
  have wrong := (uniq _ eq.symm).trans (uniq _ bad.symm).symm
  have hk := congrArg (fun z : Fiber ↦ z.val.imK) wrong
  norm_num [iQ, jQ, Metric.unitSphere.coe_mul] at hk

-- The two coordinate quaternion axes project to opposite poles of the round sphere.
example : let x : Total := ⟨(iQ.val, 0), by norm_num [iQ, normSq_def']⟩
    let y : Total := ⟨(0, jQ.val), by norm_num [jQ, normSq_def']⟩
    WithLp.ofLp (baseSphere (projectiveLine (line x))).val = (0, 1) ∧
      WithLp.ofLp (baseSphere (projectiveLine (line y))).val = (0, -1) := by
  intro x y; constructor <;> rw [projectiveLine_line, sphere_projection] <;>
    norm_num [x, y, iQ, jQ, normSq_def']

end HopfTest
