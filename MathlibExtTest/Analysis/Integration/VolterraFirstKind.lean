/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.VolterraFirstKind

open MeasureTheory Set Volterra

private theorem affine_regular : RegularKernel (fun p => 1 + p.2 - p.1) (fun _ => 1) where
  continuous_kernel := by fun_prop
  continuous_partial := continuousOn_const
  hasDeriv s _ t _ := by
    simpa using (((hasDerivAt_id t).const_add 1).sub_const s).hasDerivWithinAt (s := Ici s)

-- The diagonal contributes one, whereas the integral of the partial derivative contributes t.
example {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt
    (fun u => ∫ s in (0 : ℝ)..u, 1 + u - s) (1 + t) (Icc t (t + 1)) t := by
  simpa using affine_regular.hasDerivWithinAt_integral
    (g := fun _ => 1) continuousOn_const ht

-- Even at zero, equality of all first-kind integrals pins down continuous solutions.
example {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (h : ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, g s * (1 + t - s)) = 0) : g 0 = 0 := by
  apply affine_regular.eqOn_of_integral_eq (fun _ _ => by simp) hg
    (h := fun _ => 0) continuousOn_const (fun t ht => by simpa using h t ht)
    (show 0 ∈ Ici (0 : ℝ) by simp)
