/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlternatingProjections
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Analysis.InnerProductSpace.AlternatingProjections
open scoped InnerProductSpace

namespace AlternatingProjectionsTest

-- All common directions must be removed: the unreduced unit-ball supremum would be one for
-- any nonzero U, whereas the Friedrichs cosine of U with itself is zero.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : ClosedSubmodule ℂ E) : friedrichsCosine U U = 0 := by
  have h := kayalar_weinert U U 1 le_rfl
  simpa [U.toSubmodule.isIdempotentElem_starProjection.eq] using h.symm

private abbrev E := EuclideanSpace ℝ (Fin 2)
private noncomputable def u : E := EuclideanSpace.single 0 1
private noncomputable def v : E := WithLp.toLp 2 ![(3/5 : ℝ), 4/5]
private noncomputable def line (w : E) : ClosedSubmodule ℝ E :=
  ⟨ℝ ∙ w, (ℝ ∙ w).isClosed_of_finiteDimensional⟩

-- The lines spanned by (1,0) and (3/5,4/5) have zero intersection. Compute the cosine from
-- the rank-one product, then the exact second-iterate error: 27/125, not (3/5)^2 or (3/5)^4.
example : friedrichsCosine (line u) (line v) = 3/5 ∧
    ‖((line v).toSubmodule.starProjection * (line u).toSubmodule.starProjection) ^ 2 -
      (line u ⊓ line v).toSubmodule.starProjection‖ = 27/125 := by
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single]
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by norm_num [EuclideanSpace.norm_sq_eq, v, Fin.sum_univ_two]
    nlinarith [norm_nonneg v]
  have huv : ⟪v, u⟫_ℝ = 3/5 := by norm_num [u, v, EuclideanSpace.inner_single_right]
  have hbot : (line u ⊓ line v).toSubmodule = ⊥ := by
    change (ℝ ∙ u) ⊓ (ℝ ∙ v) = ⊥
    apply Disjoint.eq_bot
    apply Submodule.disjoint_span_singleton.mpr
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    have h := congrArg (fun w : E ↦ w 1) ha
    norm_num [u, v, EuclideanSpace.single, Pi.single_apply] at h
  have hT : (line v).toSubmodule.starProjection * (line u).toSubmodule.starProjection =
      (3/5 : ℝ) • InnerProductSpace.rankOne ℝ v u := by
    apply ContinuousLinearMap.ext; intro x
    change (ℝ ∙ v).starProjection ((ℝ ∙ u).starProjection x) = _
    rw [Submodule.starProjection_unit_singleton ℝ hu, Submodule.starProjection_unit_singleton ℝ hv,
      inner_smul_right, huv]
    simp only [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]; ring_nf
  have hc := kayalar_weinert (line u) (line v) 1 le_rfl
  have hzero : line u ⊓ line v = ⊥ := ClosedSubmodule.toSubmodule_injective hbot
  rw [hT, hzero] at hc
  change ‖_ ^ 1 - (⊥ : Submodule ℝ E).starProjection‖ = _ at hc
  rw [Submodule.starProjection_bot] at hc
  have hc' : friedrichsCosine (line u) (line v) = 3/5 := by
    norm_num [norm_smul, InnerProductSpace.norm_rankOne, hv, hu] at hc
    linarith
  refine ⟨hc', ?_⟩
  rw [kayalar_weinert _ _ _ (by decide), hc']; norm_num

end AlternatingProjectionsTest
