/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LayerOverlapSwapGain
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (a b : ℝ) (pa : 0 < a) (ab : a < b) :
    let mass := fun (T : Finset I) (x y : Bool) => if T.card+x.toNat+y.toNat=1 then
      (∏ i∈T,w i)*(if x then a else 1)*(if y then b else 1) else 0
    let Z := ∑ T, ∑ x, ∑ y, mass T x y
    let hit := fun j : Bool => (∑ T, ∑ x : Bool, ∑ y : Bool,
      if 1 ≤ (if j then y else x).toNat then mass T x y else 0)/Z
    0 < Z → hit false < hit true := by
  intro mass Z hit pz
  have cert := layer_overlap_swap_gain w hw a b pa ab.le 1 0 ∅
  have better := (cert pz).2.2.1.mpr ⟨ab, ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩⟩
  simpa [hit, Z, mass, Fintype.sum_bool] using better
