/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshDropoutPenalty
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {I : Type*} [Fintype I] (label : I → Finset (Fin n)) (p : BoolCube n → ℝ)
    (q : Finset (Fin n) → ℝ) (norm : (∑ M,q M)=1) (y : BoolCube n → ℝ) :
    let v := fun S : Finset (Fin n) => ∑ M,if S⊆M then q M else 0
    let K := fun i j => (∑ x,p x*cubeChi n (label i) x*cubeChi n (label j) x)*
      (v (label i∪label j)/(v (label i)*v (label j))-1)
    (∀ i,0<v (label i)) → ∀ i j,i≠j → K i j≠0 →
      ∃ c : I → ℝ,(∑ u,∑ s,c u*c s*K u s)≠∑ u,c u^2*K u u := by
  intro v K pos i j ne nz; by_contra! diagonal
  exact nz (((walsh_dropout_penalty label p q norm y pos).2.mp diagonal) i j ne)
