/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ComparisonSelectedEvenLoss
import Mathlib.Tactic

open Finset InformationTheory

-- Selecting by any function of the observed gap does not alter the weighted
-- chance of a two-sided error exceeding a fixed threshold.
example {I : Type*} [Fintype I] (p x y : I → ℝ) (e : I ≃ I)
    (mass : ∀ i, p (e i)=p i) (sx : ∀ i, x (e i)= -y i) (sy : ∀ i, y (e i)= -x i)
    (q : ℝ → ℝ) (t : ℝ) :
    let L := fun z : ℝ => if t < abs z then (1:ℝ) else 0
    (∑ i,p i*(q (x i-y i)*L (x i)+(1-q (x i-y i))*L (y i)))=∑ i,p i*L (y i) := by
  intro L
  have h := ((comparison_selected_even_loss p x y e mass sx sy).1 (fun _ => 1) q L
    (by intro z; simp [L])).1
  simpa only [one_mul] using h
