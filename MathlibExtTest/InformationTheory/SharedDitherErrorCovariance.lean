/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedDitherErrorCovariance
import Mathlib.Tactic

open MeasureTheory InformationTheory

-- A third-step separation gives negative error covariance, but the average
-- still has strictly larger quadratic distortion than at half a step.
example : let r : ℝ := 1/3
    let e := fun u : ℝ => 1/2-u
    let E := fun F : ℝ → ℝ → ℝ => (∫ u in (0:ℝ)..(1-r), F (e u) (e u-r)) +
      ∫ u in (1-r)..1, F (e u) (e u+1-r)
    E (fun x y => x*y) = -1/36 ∧ 1/48 < E (fun x y => ((x+y)/2)^2) := by
  intro r e E
  have h := shared_dither_error_covariance r
  have c := h.2.2.2.2.1; have m := h.2.2.2.2.2.1
  change E (fun x y => x*y) = _ at c; change E (fun x y => ((x+y)/2)^2) = _ at m
  rw [c,m]; norm_num [r]
