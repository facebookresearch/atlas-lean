/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ResolutionModularity

/-! # Importing tests for ordered weighted modularity -/

namespace ResolutionModularityTest

open ResolutionModularity

private def oneEdge : Network Bool where
  weight i j := if i = j then 0 else 1
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by decide

private def one : {q : ℚ // 0 < q} := ⟨1, by decide⟩
private def two : {q : ℚ // 0 < q} := ⟨2, by decide⟩
private def three : {q : ℚ // 0 < q} := ⟨3, by decide⟩

-- One unit edge: singleton vs. all-in-one at the ordinary resolution; a tie at two.
example : oneEdge.score one id = -1 / 2 ∧ oneEdge.score one (fun _ => false) = 0 := by decide
example : oneEdge.score two id = oneEdge.score two (fun _ => false) := by decide
example : oneEdge.score three (fun _ => false) - oneEdge.score three id = -1 / 2 := by decide

-- Diagonal weight three at the first vertex and one undirected crossing of weight one.
-- Degrees are four and one; mass five counts the loop once, not twice.
private def looped : Network Bool where
  weight i j := if i = j then (if i = false then 3 else 0) else 1
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by decide

example : looped.degree false = 4 ∧ looped.degree true = 1 ∧ looped.mass = 5 := by decide

-- Compute scores without using the merge theorem: the sign switches at five fourths.
example : looped.score one (fun _ => false) - looped.score one id = 2 / 25 ∧
    looped.score ⟨5 / 4, by decide⟩ (fun _ => false) = looped.score ⟨5 / 4, by decide⟩ id ∧
    looped.score two (fun _ => false) - looped.score two id = -6 / 25 := by decide

-- Specialize the public merge law with symbolic resolution. Its two block volumes are
-- different, so using the square of either volume would give the wrong slope.
example (γ : {q : ℚ // 0 < q}) :
    looped.score γ (fun _ => false) - looped.score γ id = 2 / 5 * (1 - γ.val / 5 * 4) := by
  have hr : (fun i : Bool => if id i = true then false else id i) = (fun _ => false) := by
    funext i
    cases i <;> rfl
  have hD : looped.mass = 5 := by decide
  have hw : looped.between (fiber id false) (fiber id true) = 1 := by decide
  have hf : looped.volume (fiber id false) = 4 := by decide
  have ht : looped.volume (fiber id true) = 1 := by decide
  simpa only [hr, hD, hw, hf, ht, mul_one] using
    looped.score_merge_sub γ id false true (by decide)

-- A client can regroup a nonconstant labeling, without picking an ad hoc vertex instance.
example {V L : Type*} [Fintype V] [Fintype L] [DecidableEq L] (G : Network V) (c : V → L) :
    G.score one c = ∑ a : L, (G.between (fiber c a) (fiber c a) / G.mass -
      (G.volume (fiber c a) / G.mass) ^ 2) := by
  simpa [one] using G.score_eq_sum_blocks one c

-- Only the vertices, not the ambient label type, need to be finite for a merge.
-- The unused target label has zero volume even when labels are natural numbers.
private def natLabel (i : Bool) : ℕ := if i then 1 else 0

example : looped.score one (fun i => if natLabel i = 1 then 7 else natLabel i) =
    looped.score one natLabel :=
  looped.score_merge_zero_volume one natLabel 7 1 (by decide) (by decide)

private def isolated : Network Bool where
  weight i j := if i = false ∧ j = false then 2 else 0
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by decide

-- A nonempty block can also have volume zero: the second vertex is isolated.
example : fiber (id : Bool → Bool) true ≠ ∅ ∧ isolated.volume (fiber id true) = 0 ∧
    isolated.score two id = isolated.score two (fun _ => true) := by decide

end ResolutionModularityTest
