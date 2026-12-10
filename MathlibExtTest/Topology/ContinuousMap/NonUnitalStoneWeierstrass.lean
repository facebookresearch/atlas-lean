/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.ContinuousMap.NonUnitalStoneWeierstrass
import Mathlib.Analysis.Complex.Basic

open Set ContinuousMap

-- On a one-point space any one nonzero value suffices, with no unitality assumption.
example (A : NonUnitalStarSubalgebra ℂ C(Unit, ℂ)) (f : C(Unit, ℂ))
    (hf : f ∈ A) (h : f () ≠ 0) : Dense (A : Set C(Unit, ℂ)) := by
  apply dense_nonUnitalStarSubalgebra_of_separates A
  · rintro ⟨⟩ ⟨⟩ hne
    exact (hne rfl).elim
  · rintro ⟨⟩
    exact ⟨f, hf, h⟩

private def shiftedCoord : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x => x.1 + 2, continuous_subtype_val.add continuous_const⟩

-- No constant polynomial is needed: the shifted coordinate separates and never vanishes.
example (A : NonUnitalSubalgebra ℝ C(Icc (0 : ℝ) 1, ℝ)) (hg : shiftedCoord ∈ A) :
    Dense (A : Set C(Icc (0 : ℝ) 1, ℝ)) := by
  apply dense_nonUnitalSubalgebra_real_of_separates A
  · intro x y hxy
    exact ⟨shiftedCoord, hg, fun e => hxy (Subtype.ext (add_right_cancel e))⟩
  · intro x
    refine ⟨shiftedCoord, hg, ?_⟩
    change x.1 + 2 ≠ 0
    linarith [x.2.1]

example : ¬ Dense {f : C(ℝ, ℝ) | f 0 = 0} :=
  not_dense_of_common_zero _ 0 fun _ h => h

-- Conversely, a dense family must have a member nonzero at the chosen point.
example (A : Set C(ℝ, ℝ)) (hd : Dense A) : ∃ f ∈ A, f 0 ≠ 0 := by
  by_contra! hall
  exact not_dense_of_common_zero A 0 hall hd
