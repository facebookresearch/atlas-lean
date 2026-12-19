/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.JacobiBernstein
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JacobiBernsteinTest
open Polynomial Real MeasureTheory

-- For the unweighted interval and degree at most two, the squared-norm factor is six.
example (p : ℝ[X]) (d : p.natDegree ≤ 2) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * p.derivative.eval x ^ 2) ≤
      6 * ∫ x in (-1 : ℝ)..1, p.eval x ^ 2 := by
  have h := (jacobi_weighted_bernstein 0 0 (by norm_num) (by norm_num) 2).1 p d
  norm_num at h; exact h

-- A singularity only at −1: the corresponding extremal linear polynomial is −1−2x, not −1+2x.
example : let w (x : ℝ) := (1 + x) ^ (-(1 / 2) : ℝ) * (1 - x) ^ (1 / 2 : ℝ)
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * 4 * w x) =
      2 * ∫ x in (-1 : ℝ)..1, (-1 - 2 * x) ^ 2 * w x := by
  let j : ℝ[X] := (shiftedJacobi ((-1 / 2 : ℝ) + 1) ((1 / 2 : ℝ) + 1) 1).comp (C (1 / 2) * (X + 1))
  have poly : j = -1 - C 2 * X := by
    dsimp [j]; rw [shiftedJacobi_one, sub_comp, one_comp, mul_comp, C_comp, X_comp]
    apply Polynomial.funext; intro x; norm_num; ring
  have h := (jacobi_weighted_bernstein (-1 / 2) (1 / 2) (by norm_num) (by norm_num) 1).2.2.2
  change (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * j.derivative.eval x ^ 2 * _) =
    _ * ∫ x in (-1 : ℝ)..1, j.eval x ^ 2 * _ at h
  rw [poly] at h; norm_num [derivative_mul] at h ⊢; exact h

-- The theorem includes degree zero even if both endpoint weights are singular.
example : let J := (shiftedJacobi (1 / 2) (1 / 2) 0).comp (C (1 / 2) * (X + 1))
    0 < ∫ x in (-1 : ℝ)..1,
      J.eval x ^ 2 * ((1 + x) ^ (-(1 / 2) : ℝ) * (1 - x) ^ (-(1 / 2) : ℝ)) := by
  have h := (jacobi_weighted_bernstein (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) 0).2.2.1
  norm_num at h ⊢; exact h

end JacobiBernsteinTest
