/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TransitionVariationOfConstants

open ControlTheory MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
open scoped Matrix.Norms.Operator

namespace MathlibExtTest.Analysis.ODE.TransitionVariationOfConstants

private theorem hX (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 * 1) t := by
  rw [zero_mul]
  exact hasDerivAt_const t _

private theorem hXdet (t : ℝ) : IsUnit ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t).det := by
  simp

-- For `A = 0` and the constant fundamental matrix `X = I`, the transition composes, and every
-- other invertible fundamental matrix has the same transition.
example (t s r : ℝ) :
    transition (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t s *
        transition (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) s r =
      transition (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t r :=
  ((variationOfConstants_fundamental (m := 1)).1 (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) continuous_const continuous_const continuous_const hX hXdet).2.2.1 t s r

example (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hY : ∀ t, HasDerivAt Y (0 * Y t) t)
    (hYdet : ∀ t, IsUnit (Y t).det) (t s : ℝ) :
    transition Y t s = transition (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t s :=
  ((variationOfConstants_fundamental (m := 1)).1 (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) continuous_const continuous_const continuous_const hX hXdet).1 Y hY hYdet t s

end MathlibExtTest.Analysis.ODE.TransitionVariationOfConstants
