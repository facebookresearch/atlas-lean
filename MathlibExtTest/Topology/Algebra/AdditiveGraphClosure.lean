/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.AdditiveGraphClosure
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-! # Continuous lines, dense scalar graphs, and proper intermediate graph closures -/

open Set

namespace AdditiveGraphClosureTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.2, Exercise 3.2.16, p. 128, https://www.jirka.org/ra/.
-- The suggested route passes from continuity at zero to continuity everywhere and uses
-- rational homogeneity. Mathlib supplies those steps for additive homomorphisms.
example (f : ℝ → ℝ) (hc : ContinuousAt f 0) (ha : ∀ x y, f (x + y) = f x + f y) :
    ∃ a : ℝ, ∀ x, f x = a * x := by
  let F := AddMonoidHom.mk' f ha
  have hF : Continuous F := continuous_of_continuousAt_zero F hc
  exact ⟨f 1, fun x ↦ by simpa [F, smul_eq_mul, mul_comm] using map_real_smul F hF x 1⟩

-- The identity has zero defect space and its graph stays a line, rather than filling the plane.
example : (AddMonoidHom.id ℝ).graphDefectSpace = ⊥ ∧
    closure ((AddMonoidHom.id ℝ).graph : Set (ℝ × ℝ)) = {p | p.2 = p.1} := by
  let f := AddMonoidHom.id ℝ
  have hk := (f.continuous_comp_iff_graphDefectSpace_le_ker (ContinuousLinearMap.id ℝ ℝ)).mp
    (show Continuous (fun t : ℝ ↦ t) from continuous_id)
  have hD : f.graphDefectSpace = ⊥ := le_antisymm (fun v hv ↦ (Submodule.mem_bot ℝ).mpr (hk hv))
    bot_le
  refine ⟨hD, ?_⟩
  rw [AddMonoidHom.closure_graph_eq_defect_fibers, show (AddMonoidHom.id ℝ).graphDefectSpace = ⊥
    from hD]; ext p; simp [smul_eq_mul, sub_eq_zero]

private theorem exists_rational_projection : ∃ a : ℝ →+ ℝ, a 1 = 1 ∧
    (∀ x, ∃ q : ℚ, a x = q) ∧ ¬ Continuous a := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let a := (Rat.castHom ℝ).toAddMonoidHom.comp L.toAddMonoidHom
  have h1 : a 1 = 1 := by change (L 1 : ℝ) = 1; rw [hL]; norm_num
  refine ⟨a, h1, fun x ↦ ⟨L x, rfl⟩, fun ha ↦ ?_⟩
  have he := map_real_smul a ha (Real.sqrt 2) 1
  have hs : a (Real.sqrt 2) = Real.sqrt 2 := by simpa [h1, smul_eq_mul] using he
  exact irrational_sqrt_two ⟨L (Real.sqrt 2), hs⟩

-- Density can occur even when all attained values are rational: graph closure is not graph image.
example : ∃ a : ℝ →+ ℝ, Dense (a.graph : Set (ℝ × ℝ)) ∧ ∀ x, ∃ q : ℚ, a x = q := by
  obtain ⟨a, _, hq, ha⟩ := exists_rational_projection
  exact ⟨a, a.dense_graph_iff_not_continuous_real.mpr ha, hq⟩

-- A vector-valued example with a proper intermediate closure. The first coordinate stays
-- equal to the parameter, while the second coordinate is completely free in the closure.
example : ∃ f : ℝ →+ ℝ × ℝ, closure (f.graph : Set (ℝ × (ℝ × ℝ))) = {p | p.2.1 = p.1} ∧
    f.graphDefectSpace = (ContinuousLinearMap.fst ℝ ℝ ℝ).ker := by
  obtain ⟨a, _, _, ha⟩ := exists_rational_projection
  let f := (AddMonoidHom.id ℝ).prod a
  have hd := a.dense_graph_iff_not_continuous_real.mpr ha
  let push (q : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (q.1, (q.1, q.2))
  have hpush : Continuous push := continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  have him : closure (a.graph : Set (ℝ × ℝ)) ⊆ push ⁻¹' closure (f.graph : Set _) := by
    apply closure_minimal _ (isClosed_closure.preimage hpush)
    rintro ⟨x,y⟩ h
    change (x, (x, y)) ∈ closure (f.graph : Set (ℝ × (ℝ × ℝ)))
    apply subset_closure
    change (x, a x) = (x, y)
    exact Prod.ext rfl (show a x = y from h)
  have hG : closure (f.graph : Set (ℝ × (ℝ × ℝ))) = {p | p.2.1 = p.1} := by
    apply le_antisymm
    · apply closure_minimal _ (isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst)
      intro ⟨x, y, z⟩ h; exact (congrArg Prod.fst (AddMonoidHom.mem_graph.mp h)).symm
    · rintro ⟨x, y, z⟩ (he : y = x); subst y; exact him (hd (x, z))
  refine ⟨f, hG, ?_⟩
  ext v
  have H : (0, v) ∈ closure (f.graph : Set (ℝ × (ℝ × ℝ))) ↔ v ∈ f.graphDefectSpace := by
    rw [f.closure_graph_eq_defect_fibers]
    change v - (0 : ℝ) • f 1 ∈ f.graphDefectSpace ↔ _
    simp
  rw [← H, hG]; rfl

-- For an invisible defect direction, continuous observations remain possible; the noisy
-- coordinate itself need not be continuous.
example : ∃ f : ℝ →+ ℝ × ℝ, f.graphDefectSpace ≤ (ContinuousLinearMap.fst ℝ ℝ ℝ).ker ∧
    ¬ f.graphDefectSpace ≤ (ContinuousLinearMap.snd ℝ ℝ ℝ).ker := by
  obtain ⟨a, _, _, ha⟩ := exists_rational_projection
  let f := (AddMonoidHom.id ℝ).prod a
  exact ⟨f, (f.continuous_comp_iff_graphDefectSpace_le_ker _).mp continuous_id,
    fun h ↦ ha ((f.continuous_comp_iff_graphDefectSpace_le_ker _).mpr h)⟩

end AdditiveGraphClosureTest
