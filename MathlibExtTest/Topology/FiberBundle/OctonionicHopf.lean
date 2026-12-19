/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.OctonionicHopf

/-! # Nonunit slopes and noncommuting fiber coordinates in the two Hopf charts -/

open OctonionicHopf Quaternion Metric
noncomputable section
namespace OctonionChartTest
local notation "Q" => ℍ[ℝ]

private def iO : O := WithLp.toLp 2 ((⟨0, 1, 0, 0⟩ : Q), 0)
private def jO : O := WithLp.toLp 2 ((⟨0, 0, 1, 0⟩ : Q), 0)
private def kO : O := WithLp.toLp 2 ((⟨0, 0, 0, 1⟩ : Q), 0)
private lemma unitOfQ {q : Q} (h : normSq q = 1) : ‖WithLp.toLp 2 (q, (0 : Q))‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖q‖ ^ 2 + ‖(0 : Q)‖ ^ 2 = _
  rw [sq, ← normSq_eq_norm_mul_self, h]; norm_num
private lemma ni : ‖iO‖ = 1 := unitOfQ (by norm_num [normSq_def'])
private def j : UnitO := ⟨jO, mem_sphere_zero_iff_norm.mpr (unitOfQ (by norm_num [normSq_def']))⟩
private lemma ij : times iO jO = kO := by
  apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> ext <;> norm_num [times, iO, jO, kO]
private def q : O := (2 : ℝ) • iO
private lemma nq : ‖q‖ = 2 := by simp [q, norm_smul, ni]
private lemma qnz : q ≠ 0 := fun h ↦ by have eq := nq; rw [h, norm_zero] at eq; norm_num at eq

-- Inverting the slope 2i gives -i/2, not its conjugate -2i. In the second
-- chart the unit coordinate of the pair with original phase j is ij=k, not ji.
example : let z := (finiteChart (q, j)).val
    ∃ h : z.val.fst ≠ 0, (infinityChart.symm ⟨z, h⟩).1 = (-(1 / 2 : ℝ)) • iO ∧
      (infinityChart.symm ⟨z, h⟩).2.val = kO ∧ hopf z = compactified q := by
  intro z; obtain ⟨h, hs, hu⟩ := overlap q qnz j
  refine ⟨h, hs.trans ?_, hu.trans ?_, finiteChart_proj ..⟩
  · rw [nq]; apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> ext <;>
      norm_num [q, iO, conj]
  · rw [nq]; change (2 : ℝ)⁻¹ • times q jO = _
    rw [← ij]; apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> ext <;>
      norm_num [times, q, iO, jO]

-- At q'=0 the other affine chart has second coordinate zero, so it projects
-- to infinity rather than the finite zero value.
example : compactified.symm (hopf (infinityChart (0, j)).val) = OnePoint.infty := by
  apply (ratio _).2
  have h := congrArg Prod.snd (infinityChart_apply 0 j)
  change (infinityChart (0, j)).val.val.snd = _ at h
  exact h.trans (by apply (WithLp.equiv 2 (Q × Q)).injective; apply Prod.ext <;> simp [times])

end OctonionChartTest
