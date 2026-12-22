/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.InverseFunctionNeighborhoods

open Set EuclideanInverseFunction

private abbrev Line := Fin 1 → ℝ

-- At the lowest allowed dimension and order, reflection has an inverse on an open image.
-- The derivative of that same inverse is reflection at every image point, not just at zero.
example : ∃ (V W : Set Line) (g : Line → Line), 0 ∈ V ∧ IsOpen W ∧
    LeftInvOn g Neg.neg V ∧ RightInvOn g Neg.neg W ∧ ContDiffOn ℝ 1 g W ∧
    ∀ x ∈ V, HasFDerivAt g (ContinuousLinearEquiv.neg ℝ : Line ≃L[ℝ] Line).toContinuousLinearMap
      (-x) := by
  let e := (ContinuousLinearEquiv.neg ℝ : Line ≃L[ℝ] Line)
  have hd (x : Line) : fderiv ℝ (fun t : Line => -t) x = (e : Line →L[ℝ] Line) :=
    e.toContinuousLinearMap.fderiv
  have hi : (fderiv ℝ (fun t : Line => -t) 0).IsInvertible := ⟨e, (hd 0).symm⟩
  obtain ⟨V, W, g, _, h0, _, hw, _, _, _, hl, hr, hC, hD⟩ :=
    exists_open_inverse_of_fderiv_invertible (d := 0) (k := 0) (f := fun t : Line => -t)
      isOpen_univ (mem_univ 0) contDiffOn_id.neg hi
  refine ⟨V, W, g, h0, hw, hl, hr, hC, fun x hx => ?_⟩
  have H := (hD x hx).2
  rw [hd, ContinuousLinearMap.inverse_equiv] at H
  exact H
