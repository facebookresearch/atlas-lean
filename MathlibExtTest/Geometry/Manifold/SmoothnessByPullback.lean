/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
public import MathlibExt.Geometry.Manifold.SmoothnessByPullback

/-!
# Tests for smoothness detected by smooth real functions
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.SmoothnessByPullback

-- A curve in the plane is smooth as soon as all its compositions with smooth functions are.
example (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (h : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ f →
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (f ∘ γ)) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ γ :=
  contMDiff_iff_forall_contMDiff_comp.mpr h

-- The criterion at a finite order, for a map out of a general charted space.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] (F : M → ℝ × ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ × ℝ) 3 F ↔
      ∀ f : ℝ × ℝ → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) 3 (f ∘ F) :=
  contMDiff_iff_forall_contMDiff_comp (n := 3)

theorem contMDiff_neg' : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ -x) :=
  (show ContDiff ℝ ∞ (fun x : ℝ ↦ -x) from contDiff_neg).contMDiff

-- Negation on `ℝ` and its inverse are smooth, detected through real functions.
example : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Equiv.neg ℝ) ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Equiv.neg ℝ).symm :=
  (Equiv.contMDiff_and_contMDiff_symm_iff (Equiv.neg ℝ)).mpr
    ⟨fun _ hf ↦ hf.comp contMDiff_neg', fun _ hg ↦ hg.comp contMDiff_neg'⟩

-- The same, packaged as a diffeomorphism whose underlying map is negation.
example : ∃ d : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, ∀ x, d x = -x :=
  ⟨(Equiv.neg ℝ).toDiffeomorphOfContMDiffComp (n := ⊤) (fun _ hf ↦ hf.comp contMDiff_neg')
    (fun _ hg ↦ hg.comp contMDiff_neg'), fun _ ↦ rfl⟩

-- The criterion at order `0` (continuity), into a manifold with boundary: the interval
-- `[0, 1]`.
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (F : M → Icc (0 : ℝ) 1) :
    ContMDiff I (𝓡∂ 1) 0 F ↔
      ∀ f : Icc (0 : ℝ) 1 → ℝ, ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ f → ContMDiff I 𝓘(ℝ) 0 (f ∘ F) :=
  contMDiff_iff_forall_contMDiff_comp (n := 0)

end MathlibExtTest.Geometry.Manifold.SmoothnessByPullback
