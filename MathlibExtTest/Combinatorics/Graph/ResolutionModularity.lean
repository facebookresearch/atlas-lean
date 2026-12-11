/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Graph.ResolutionModularity

/-! # Importing tests for ordered weighted modularity -/

namespace ResolutionModularityTest

open ResolutionModularity

private def oneEdge : Network Bool where
  weight i j := if i = j then 0 else 1
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by norm_num [Fintype.sum_bool]

private def one : {q : ℚ // 0 < q} := ⟨1, by decide⟩
private def two : {q : ℚ // 0 < q} := ⟨2, by decide⟩
private def three : {q : ℚ // 0 < q} := ⟨3, by decide⟩

-- One unit edge: singleton vs. all-in-one at the ordinary resolution; a tie at two.
example : oneEdge.score one id = -1 / 2 ∧ oneEdge.score one (fun _ => false) = 0 := by
  norm_num [Network.score, Network.excess, Network.mass, Network.degree, Fintype.sum_bool,
    oneEdge, one]
example : oneEdge.score two id = oneEdge.score two (fun _ => false) := by
  norm_num [Network.score, Network.excess, Network.mass, Network.degree, Fintype.sum_bool,
    oneEdge, two]
example : oneEdge.score three (fun _ => false) - oneEdge.score three id = -1 / 2 := by
  norm_num [Network.score, Network.excess, Network.mass, Network.degree, Fintype.sum_bool,
    oneEdge, three]

-- Diagonal weight three at the first vertex and one undirected crossing of weight one.
-- Degrees are four and one; mass five counts the loop once, not twice.
private def looped : Network Bool where
  weight i j := if i = j then (if i = false then 3 else 0) else 1
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by norm_num [Fintype.sum_bool]

example : looped.degree false = 4 ∧ looped.degree true = 1 ∧ looped.mass = 5 := by
  norm_num [Network.mass, Network.degree, Fintype.sum_bool, looped]

-- Compute scores without using the merge theorem: the sign switches at five fourths.
example : looped.score one (fun _ => false) - looped.score one id = 2 / 25 ∧
    looped.score ⟨5 / 4, by norm_num⟩ (fun _ => false) = looped.score ⟨5 / 4, by norm_num⟩ id ∧
    looped.score two (fun _ => false) - looped.score two id = -6 / 25 := by
  norm_num [Network.score, Network.excess, Network.mass, Network.degree, Fintype.sum_bool,
    looped, one, two]

private theorem id_fiber (b : Bool) : fiber id b = {b} := by
  ext i
  simp [fiber]

-- Specialize the public merge law with symbolic resolution. Its two block volumes are
-- different, so using the square of either volume would give the wrong slope.
example (γ : {q : ℚ // 0 < q}) :
    looped.score γ (fun _ => false) - looped.score γ id = 2 / 5 * (1 - γ.val / 5 * 4) := by
  have hr : (fun i : Bool => if id i = true then false else id i) = (fun _ => false) := by
    funext i
    cases i <;> rfl
  have hD : looped.mass = 5 := by
    norm_num [Network.mass, Network.degree, Fintype.sum_bool, looped]
  have hw : looped.between (fiber id false) (fiber id true) = 1 := by
    norm_num [Network.between, id_fiber, looped]
  have hf : looped.volume (fiber id false) = 4 := by
    norm_num [Network.volume, id_fiber, Network.degree, Fintype.sum_bool, looped]
  have ht : looped.volume (fiber id true) = 1 := by
    norm_num [Network.volume, id_fiber, Network.degree, Fintype.sum_bool, looped]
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
    looped.score one natLabel := by
  have he : fiber natLabel 7 = ∅ := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      change i ∈ Finset.univ.filter (fun b : Bool => natLabel b = 7) at hi
      have hl : natLabel i = 7 := (Finset.mem_filter.mp hi).2
      cases i with
      | false => exact ((by decide : (0 : ℕ) ≠ 7) hl).elim
      | true => exact ((by decide : (1 : ℕ) ≠ 7) hl).elim
    · intro hi
      simp at hi
  exact looped.score_merge_zero_volume one natLabel 7 1 (by decide) (by simp [Network.volume, he])

private def isolated : Network Bool where
  weight i j := if i = false ∧ j = false then 2 else 0
  symmetric i j := by cases i <;> cases j <;> decide
  nonneg i j := by cases i <;> cases j <;> decide
  positive := by norm_num [Fintype.sum_bool]

-- A nonempty block can also have volume zero: the second vertex is isolated.
example : fiber (id : Bool → Bool) true ≠ ∅ ∧ isolated.volume (fiber id true) = 0 ∧
    isolated.score two id = isolated.score two (fun _ => true) := by
  norm_num [id_fiber, Network.volume, Network.score, Network.excess, Network.mass, Network.degree,
    Fintype.sum_bool, isolated, two]

end ResolutionModularityTest
