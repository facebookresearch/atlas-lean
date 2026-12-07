/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import MathlibExt.Geometry.Manifold.RankSemicontinuous

@[expose] public section

open scoped ContDiff Manifold Topology

namespace MathlibExtTest.Geometry.Manifold.RankSemicontinuous

-- Multiplication `ℝ² → ℝ` has surjective derivative at `(1, 0)`, hence also nearby.
example : ∀ᶠ q in 𝓝 ((1, 0) : ℝ × ℝ),
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ ↦ q.1 * q.2) q) := by
  apply eventually_surjective_mfderiv
  · filter_upwards with y
    exact (show ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1 * q.2) y by fun_prop).contMDiffAt
  · have hderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) := by
      have h :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1, 0) : ℝ × ℝ))).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1, 0) : ℝ × ℝ)))
      convert h using 1
      simp
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
    intro y
    exact ⟨(0, y), rfl⟩

-- A genuine manifold: the inclusion of the unit 2-sphere into `ℝ³`. Its immersion locus is open
-- (only the source needs to be finite-dimensional for this),
-- and its rank is at most `2` everywhere.
example : IsOpen {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Subtype.val) p)} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact ContMDiff.isOpen_setOf_injective_mfderiv (contMDiff_coe_sphere (n := 2))

example (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Module.finrank ℝ (LinearMap.range
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p).toLinearMap) ≤ 2 := by
  simpa using finrank_range_mfderiv_le_min (I := 𝓡 2) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) p

-- Boundary points are allowed: the inclusion of `[0, 1]` into `ℝ` has surjective derivative at the
-- boundary point `0`, hence at every point near it.
example : ∀ᶠ z in 𝓝 (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1),
    Function.Surjective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) z) := by
  apply eventually_surjective_mfderiv
    (Filter.Eventually.of_forall fun z ↦ contMDiff_subtypeVal_Icc z)
  intro w
  refine ⟨(show ℝ from w) • 1, ?_⟩
  rw [map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one (show ℝ from w)

-- The rank of `t ↦ t²` (zero at the origin, one elsewhere) is lower semicontinuous.
example : LowerSemicontinuous fun t : ℝ ↦
    Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ s ^ 2) t).toLinearMap) :=
  ContMDiff.lowerSemicontinuous_finrank_range_mfderiv
    (show ContDiff ℝ 1 (fun s : ℝ ↦ s ^ 2) by fun_prop).contMDiff

-- The surjectivity criterion in rank terms, for the identity of `ℝ`.
example (t : ℝ) :
    Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t).toLinearMap) = 1 := by
  rw [← Module.finrank_self ℝ, ← surjective_mfderiv_iff_finrank_range_eq id t, mfderiv_id]
  exact Function.surjective_id

-- The injectivity criterion in rank terms, for the identity of `ℝ`.
example (t : ℝ) :
    Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t).toLinearMap) = 1 := by
  rw [← Module.finrank_self ℝ, ← injective_mfderiv_iff_finrank_range_eq id t, mfderiv_id]
  exact Function.injective_id

-- Regression test: the injectivity statements need no finite-dimensionality of the target. Here
-- the target is an arbitrary real normed space.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ∀ᶠ y in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) 1 f y)
    (h : Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) f 0)) :
    ∀ᶠ y in 𝓝 (0 : ℝ), Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) f y) :=
  eventually_injective_mfderiv hf h

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) 1 f) :
    IsOpen {t : ℝ | Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) f t)} :=
  hf.isOpen_setOf_injective_mfderiv

end MathlibExtTest.Geometry.Manifold.RankSemicontinuous
