/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.MeasureTheory.Function.NullImageOfDifferentiable

/-!
# Tests for null images of differentiable maps

Differentiable and Lipschitz curves in the plane have null images; maps with an explicit,
nowhere surjective derivative have null images, both between spaces of the same dimension and
into a space of larger dimension; and a differentiable map sends a line to a null set.
-/

@[expose] public section

open Set MeasureTheory Module

namespace MathlibExtTest.MeasureTheory.Function.NullImageOfDifferentiable

-- A differentiable curve in `ℝ²` has a null image, for Lebesgue measure.
example (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : Differentiable ℝ γ) :
    volume (range γ) = 0 := by
  rw [← image_univ]
  exact hγ.differentiableOn.addHaar_image_eq_zero_of_finrank_lt_finrank volume (by simp)

-- The same for any additive Haar measure and a locally Lipschitz curve.
example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] (γ : ℝ → ℝ × ℝ) {K : NNReal}
    (hγ : LipschitzWith K γ) : μ (range γ) = 0 := by
  rw [← image_univ]
  exact addHaar_image_eq_zero_of_locally_lipschitzOn_of_finrank_lt_finrank μ
    (fun x _ ↦ ⟨K, univ, Filter.univ_mem, hγ.lipschitzOnWith⟩) (by simp)

-- The map `(x, y) ↦ (x, x)` from `ℝ × ℝ` to `ℝ × ℝ`: its derivative is never surjective, so its
-- image (the diagonal) is null.
example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    μ (range fun p : ℝ × ℝ ↦ (p.1, p.1)) = 0 := by
  rw [← image_univ]
  refine addHaar_image_eq_zero_of_hasFDerivWithinAt_of_not_surjective μ le_rfl
    (f' := fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun x _ ↦ ((hasFDerivAt_fst).prodMk hasFDerivAt_fst).hasFDerivWithinAt) fun x _ h ↦ ?_
  obtain ⟨q, hq⟩ := h (0, 1)
  simp [Prod.ext_iff] at hq
  linarith [hq.1, hq.2]

-- Between two different spaces of the same dimension: a constant map `ℝ × ℝ → (Fin 2 → ℝ)`, whose
-- derivative is zero.
example (μ : Measure (Fin 2 → ℝ)) [μ.IsAddHaarMeasure] (c : Fin 2 → ℝ) :
    μ ((fun _ : ℝ × ℝ ↦ c) '' univ) = 0 := by
  refine addHaar_image_eq_zero_of_hasFDerivWithinAt_of_not_surjective μ (by simp)
    (f' := fun _ ↦ 0) (fun x _ ↦ (hasFDerivAt_const c x).hasFDerivWithinAt) fun x _ h ↦ ?_
  obtain ⟨q, hq⟩ := h (fun _ ↦ 1)
  simpa using congrFun hq 0

-- A set of Hausdorff dimension `1`, here a line, has null image in `ℝ × ℝ` under any map
-- differentiable on it.
example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] (f : ℝ × ℝ → ℝ × ℝ)
    (hf : Differentiable ℝ f) : μ (f '' range fun t : ℝ ↦ (t, 0)) = 0 := by
  refine hf.differentiableOn.addHaar_image_eq_zero_of_dimH_lt_finrank μ ?_
  have h : dimH (range fun t : ℝ ↦ (t, (0 : ℝ))) ≤ 1 := by
    have := (show Differentiable ℝ fun t : ℝ ↦ (t, (0 : ℝ)) by fun_prop).dimH_range_le
    simpa using this
  refine h.trans_lt ?_
  simp

-- A map Lipschitz near each point of a proper subset, here `x ↦ (x, 1 / x)` on `(0, ∞)`, has
-- null image.
example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    μ ((fun x : ℝ ↦ (x, 1 / x)) '' Ioi 0) = 0 := by
  refine addHaar_image_eq_zero_of_locally_lipschitzOn_of_finrank_lt_finrank μ
    (fun x (hx : 0 < x) ↦ ?_) (by simp)
  have hd : ContDiffAt ℝ 1 (fun x : ℝ ↦ (x, 1 / x)) x :=
    contDiffAt_id.prodMk (contDiffAt_const.div contDiffAt_id hx.ne')
  obtain ⟨K, t, ht, hK⟩ := hd.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

-- The strict branch of the non-surjectivity criterion: a curve `ℝ → ℝ × ℝ` with its derivative.
example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    μ (range fun t : ℝ ↦ (t, t)) = 0 := by
  rw [← image_univ]
  refine addHaar_image_eq_zero_of_hasFDerivWithinAt_of_not_surjective μ (by simp)
    (f' := fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
    (fun x _ ↦ ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt) fun x _ h ↦ ?_
  obtain ⟨q, hq⟩ := h (0, 1)
  simp [Prod.ext_iff] at hq
  linarith [hq.1, hq.2]

end MathlibExtTest.MeasureTheory.Function.NullImageOfDifferentiable
