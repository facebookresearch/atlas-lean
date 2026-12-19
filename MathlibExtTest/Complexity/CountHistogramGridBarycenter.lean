/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountHistogramGridBarycenter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (k : ℕ) (w : I → ℝ) (pos : ∀ i,0<w i) (unit : ∑ i,w i=1)
    (a : I → Fin (k+1) → ℝ) (sorted : ∀ i,Monotone (a i)) :
    let h := fun j => round (∑ i,w i*a i j)
    ∀ c : Fin (k+1) → ℤ,Monotone c → (∃ j,|(h j:ℝ)-(∑ i,w i*a i j)| <
      |(c j:ℝ)-(∑ i,w i*a i j)|) →
      (∑ i,w i*∑ j,((h j:ℝ)-a i j)^2)<∑ i,w i*∑ j,((c j:ℝ)-a i j)^2 := by
  intro h c mono ⟨j,lt⟩; have v := (count_histogram_grid_barycenter k w pos unit a sorted).2
    c mono (fun _ => Equiv.refl _)
  exact lt_of_le_of_ne v.1 (fun eq => lt.ne ((v.2.mp eq).1 j).symm)
