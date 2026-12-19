/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountPathSteinWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (p : Fin (n+1) → ℝ) (hp : ∀ i,0<p i) (mass : (∑ i,p i)=1) :
    let E := fun f : Fin (n+1) → ℝ => ∑ k,p k*f k
    let cov := fun f g => E (fun k => f k*g k)-E f*E g
    let X := fun k : Fin (n+1) => (k.val:ℝ)
    let w := fun i : Fin n => cov X (fun k => if i.val<k.val then 1 else 0)
    cov X X=∑ i,w i := by
  intro E cov X w; have id := (count_path_stein_weights n p hp mass).2.1 X
  simpa [X,E,cov,w] using id
