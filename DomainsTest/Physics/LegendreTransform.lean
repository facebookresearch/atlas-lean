/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.LegendreTransform

open WantedExt.Physics
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

-- The open chart for a boundaryless model gives exactly the extended-chart formula.
example (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) (y : E) : legendreFormInChart I α x y =
      (α ((extChartAt I x).symm y)).compContinuousLinearMap
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) := rfl

example : legendreSmoothForm (M := M) (k := k) I 0 := by
  intro x
  refine (contDiffOn_const (c := (0 : ContinuousAlternatingMap ℝ E ℝ (Fin k)))).congr fun y _ => ?_
  ext
  rfl

-- On the line, the zero Lagrangian has zero fiber derivative, but the canonical cotangent form
-- still pairs the positive position and momentum directions to +1.
example :
    let I := 𝓘(ℝ, ℝ)
    let J := I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)
    let C := Bundle.TotalSpace (ℝ →L[ℝ] ℝ)
      (fun q : ℝ => TangentSpace I q →L[ℝ] Bundle.Trivial ℝ ℝ q)
    let θ := fun p : C => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
      (p.2.comp (mfderiv J I (fun z : C => z.proj) p))
    ∀ p : C, legendreFormInChart J (fun z => -legendreExteriorDerivative J θ z) p
      (extChartAt J p p) ![(1, 0), (0, ContinuousLinearMap.id ℝ ℝ)] = 1 := by
  intro I J C θ p
  have h := legendreTransform_hyperregular (E := ℝ) 1 (by decide) (by simp) ℝ
    (fun _ => 0) contMDiff_const
  have hc := h.2.2.2.2.2.2.2.1 p _ (mem_extChartAt_target (I := J) p)
  simpa using hc.2 (1, 0) (0, ContinuousLinearMap.id ℝ ℝ)
