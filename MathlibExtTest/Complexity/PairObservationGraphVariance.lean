/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairObservationGraphVariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Bool → Bool → ℝ) (hn : 0<n) (sy : ∀ a b,F a b=F b a)
    (G : Finset (Fin n × Fin n)) (hg : G.Nonempty) (ord : ∀ e∈G,e.1<e.2)
    (balanced : F true true=F false false) :
    let m := (G.card:ℝ)
    let b := (F true true-2*F true false+F false false)/4
    let mu := (F true true+2*F true false+F false false)/4
    (𝔼 x : BoolCube n,((∑ e∈G,F (x e.1) (x e.2))/m-mu)^2)=b^2/m := by
  intro m b mu; have eq := (pair_observation_graph_variance hn F sy G hg ord).2.2.2.mpr
    (Or.inl (show (F true true-F false false)/4=0 by rw [balanced]; simp))
  simpa only [m,mu,b,balanced,sub_self,zero_div,zero_pow (by decide : 2≠0),mul_zero,zero_add] using eq
