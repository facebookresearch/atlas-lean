/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingOpenMappingFrechet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Tests for the Fréchet open mapping theorem

The examples use a projection with nonzero kernel, a proper nonzero inclusion, both cases of
zero-map surjectivity, and consequences connecting the continuity criteria and norm comparisons.
The complex counterexample has a meagre, nonclosed range.

## Main results

The tested theorem is
`MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted.open_mapping_frechet`.
The private helpers are
`MathlibExtTest.Analysis.LocallyConvex.FrechetOpenMappingOpenMappingFrechet.normed_frechet` and
`MathlibExtTest.Analysis.LocallyConvex.FrechetOpenMappingOpenMappingFrechet.projection`.

Source: Frédéric Paulin, [*Topologie, analyse et calcul
différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf),
ENS, 2008–2009: Definition 3.15(3), pp. 113–114 (invariant complete metric). The closed-subspace
quotient result is posed as an exercise in E.45(i), p. 116, with solution pp. 119–120. Theorem
6.26, its proof and subsequent remark, Corollaries 6.27–6.28, Theorem 6.29 and its sequential
criterion, and Proposition 6.30, pp. 197–199, give the open mapping, proper-range meagreness, norm
and continuity results. For a bounded operator with nonclosed range see J. K. Hunter and B.
Nachtergaele, [*Applied Analysis*, ch.
5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), Examples 5.3 and 5.28, pp. 92 and
104: the Volterra integral on the continuous functions on the unit interval, with the supremum
norm. The zero-map surjectivity criterion is elementary, not a separate assertion by Paulin; it is
proved over general scalar fields in
`MathlibExtTest/Analysis/LocallyConvex/FrechetOpenMapping.lean:45–54`.
-/

open Filter Function Set
open scoped Topology

namespace MathlibExtTest.Analysis.LocallyConvex.FrechetOpenMappingOpenMappingFrechet

open MathlibExt.Analysis.FunctionalAnalysis.ScottishBook15Point1Wanted (IsTypeF)
open MathlibExt.Analysis.LocallyConvex.FrechetOpenMappingWanted (open_mapping_frechet)

private theorem normed_frechet (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] :
    letI := Module.restrictScalars ℝ 𝕜 E
    IsTypeF E ∧ LocallyConvexSpace ℝ E ∧ ContinuousSMul 𝕜 E := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  refine ⟨⟨dist, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm,
    dist_triangle, fun x y z ↦ by simp [dist_eq_norm], fun U ↦ ?_, ?_,
    continuous_add, continuous_smul⟩, inferInstance, inferInstance⟩
  · simpa only [Metric.ball, subset_def, mem_ofPred_eq, dist_comm] using
      (Metric.isOpen_iff (s := U))
  · intro u hu
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ hN m n hm hn⟩)
    exact ⟨y, Metric.tendsto_atTop.1 hy⟩

private noncomputable def projection : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ

example : IsOpenMap projection ∧ IsClosed (projection.ker : Set (ℝ × ℝ)) ∧
    IsTypeF ((ℝ × ℝ) ⧸ projection.ker) ∧
    ∃ e : ((ℝ × ℝ) ⧸ projection.ker) ≃L[ℝ] ℝ,
      e (Submodule.Quotient.mk (3, 7)) = 3 := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 (ℝ × ℝ) ℝ
    (normed_frechet ℝ (ℝ × ℝ)) (normed_frechet ℝ ℝ)).1 projection
  obtain ⟨ho, hc, hq, e, he⟩ := h.1 (fun x ↦ ⟨(x, 0), rfl⟩)
  exact ⟨ho, hc, hq.1, e, he (3, 7)⟩

example : IsMeagre (range (ContinuousLinearMap.inl ℝ ℝ ℝ)) := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 ℝ (ℝ × ℝ)
    (normed_frechet ℝ ℝ) (normed_frechet ℝ (ℝ × ℝ))).1
    (ContinuousLinearMap.inl ℝ ℝ ℝ)
  apply h.2
  intro hs
  obtain ⟨x, hx⟩ := hs (0, 1)
  have he : (0 : ℝ) = 1 := congrArg Prod.snd hx
  norm_num at he

example : ¬ Surjective (0 : (ℝ × ℝ) →L[ℝ] ℝ) := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 (ℝ × ℝ) ℝ
    (normed_frechet ℝ (ℝ × ℝ)) (normed_frechet ℝ ℝ)).2.1
  exact fun hs ↦ not_subsingleton ℝ (h.mp hs)

example : Surjective (0 : (ℝ × ℝ) →L[ℝ] (⊥ : Submodule ℝ ℝ)) := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 (ℝ × ℝ) (⊥ : Submodule ℝ ℝ)
    (normed_frechet ℝ (ℝ × ℝ)) (normed_frechet ℝ (⊥ : Submodule ℝ ℝ))).2.1
  exact h.mpr inferInstance

example (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (hE : letI := Module.restrictScalars ℝ ℝ E
      IsTypeF E ∧ LocallyConvexSpace ℝ E ∧ ContinuousSMul ℝ E)
    (hF : letI := Module.restrictScalars ℝ ℝ F
      IsTypeF F ∧ LocallyConvexSpace ℝ F ∧ ContinuousSMul ℝ F)
    (e : E ≃ₗ[ℝ] F) : Continuous e ↔ Continuous e.symm := by
  constructor
  · exact ((open_mapping_frechet (𝕜 := ℝ)).1 E F hE hF).2.2.1 e
  · simpa only [LinearEquiv.symm_symm] using
      ((open_mapping_frechet (𝕜 := ℝ)).1 F E hF hE).2.2.1 e.symm

example : IsClosed (projection.toLinearMap.graph : Set ((ℝ × ℝ) × ℝ)) ∧
    ∀ (x : ℕ → ℝ × ℝ) (y : ℝ), Tendsto x atTop (𝓝 0) →
      Tendsto (projection ∘ x) atTop (𝓝 y) → y = 0 := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 (ℝ × ℝ) ℝ
    (normed_frechet ℝ (ℝ × ℝ)) (normed_frechet ℝ ℝ)).2.2.2 projection.toLinearMap
  exact ⟨h.1.mp projection.continuous, h.2.1.mp projection.continuous⟩

example (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (hE : letI := Module.restrictScalars ℝ ℝ E
      IsTypeF E ∧ LocallyConvexSpace ℝ E ∧ ContinuousSMul ℝ E)
    (hF : letI := Module.restrictScalars ℝ ℝ F
      IsTypeF F ∧ LocallyConvexSpace ℝ F ∧ ContinuousSMul ℝ F)
    (S : E →ₗ[ℝ] F) :
    IsClosed (S.graph : Set (E × F)) ↔
      Continuous (fun x : WeakSpace ℝ E ↦
        toWeakSpace ℝ F (S ((toWeakSpace ℝ E).symm x))) := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 E F hE hF).2.2.2 S
  exact h.1.symm.trans h.2.2

example (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (hE : letI := Module.restrictScalars ℝ ℝ E
      IsTypeF E ∧ LocallyConvexSpace ℝ E ∧ ContinuousSMul ℝ E)
    (hF : letI := Module.restrictScalars ℝ ℝ F
      IsTypeF F ∧ LocallyConvexSpace ℝ F ∧ ContinuousSMul ℝ F)
    (S : E →ₗ[ℝ] F)
    (hs : ∀ (x : ℕ → E) (y : F), Tendsto x atTop (𝓝 0) →
      Tendsto (S ∘ x) atTop (𝓝 y) → y = 0)
    (x : ℕ → E) (a : E) (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (S ∘ x) atTop (𝓝 (S a)) := by
  have h := ((open_mapping_frechet (𝕜 := ℝ)).1 E F hE hF).2.2.2 S
  exact ((h.2.1.mpr hs).tendsto a).comp hx

example (V : Type) [AddCommGroup V] [Module ℂ V] (p q : AddGroupNorm V)
    (hp : ∀ (a : ℂ) x, p (a • x) = ‖a‖ * p x)
    (hq : ∀ (a : ℂ) x, q (a • x) = ‖a‖ * q x)
    (hpc : @CompleteSpace V p.toNormedAddCommGroup.toUniformSpace)
    (hqc : @CompleteSpace V q.toNormedAddCommGroup.toUniformSpace)
    (h : ∀ x, q x ≤ p x) : ∃ D ≥ (1 : ℝ), ∀ x, p x ≤ D * q x := by
  obtain ⟨D, -, hD⟩ := (open_mapping_frechet (𝕜 := ℂ)).2.1 V p q hp hq hpc hqc
    ⟨1, zero_le_one, fun x ↦ by simpa using h x⟩
  exact ⟨max 1 D, le_max_left _ _, fun x ↦ (hD x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

example : ∃ (E F : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : TopologicalSpace E)
    (_ : AddCommGroup F) (_ : Module ℂ F) (_ : TopologicalSpace F)
    (T : E →L[ℂ] F), IsMeagre (range T) ∧ ¬ IsClosed (range T) := by
  obtain ⟨E, F, gE, mE, tE, gF, mF, tF, hE, hF, T, hn⟩ :=
    (open_mapping_frechet (𝕜 := ℂ)).2.2
  have hs : ¬ Surjective T := fun h ↦ hn (h.range_eq ▸ isClosed_univ)
  exact ⟨E, F, gE, mE, tE, gF, mF, tF, T,
    (((open_mapping_frechet (𝕜 := ℂ)).1 E F hE hF).1 T).2 hs, hn⟩

end MathlibExtTest.Analysis.LocallyConvex.FrechetOpenMappingOpenMappingFrechet
