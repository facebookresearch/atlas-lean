/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedWalkFreeEnergy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] [Nonempty I] (A : I → I → ℝ) (nn : ∀ i j,0≤A i j)
    (r : ℝ) (pos : 0<r) (row : ∀ i,(∑ j,A i j)=r) (col : ∀ j,(∑ i,A i j)=r) :
    let T := fun i j => A i j/r
    (∑ i,(1/(Fintype.card I:ℝ))*(∑ j,T i j*(log (A i j)-log (T i j))))=log r := by
  intro T
  have v := (weighted_walk_free_energy A nn r pos (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one)
    (fun _ => zero_lt_one) (fun j => by simpa using col j) (fun i => by simpa using row i)).2.1
  simpa [T] using v
