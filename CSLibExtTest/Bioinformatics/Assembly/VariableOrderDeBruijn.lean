/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.VariableOrderDeBruijn

/-!
# Tests for variable-order navigation in a BOSS de Bruijn graph

The running example is the BOSS matrix of Figure 1 of Boucher, Bowe, Gagie, Puglisi and Sadakane
(arXiv:1411.2718), of order `K = 3`, over the alphabet `0 = $ < 1 = A < 2 = C < 3 = G < 4 = T`.
Its 13 rows are numbered from `0` here (the source numbers them from `1`). Every definition of the
module is evaluated directly on this matrix or on smaller ones, with positive and negative
examples, and the worked examples of Sections 3 and 4 of the source are reproduced.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.VariableOrderDeBruijn

open Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn
open scoped List

/-- The BOSS matrix of Figure 1 of the source, with `$, A, C, G, T` written `0, 1, 2, 3, 4`. -/
def fig : List (List ℕ × ℕ) :=
  [([0, 0, 0], 4), ([2, 3, 1], 2), ([0, 4, 1], 2), ([3, 1, 2], 3), ([3, 1, 2], 4),
    ([4, 1, 2], 3), ([3, 4, 2], 3), ([1, 2, 3], 1), ([1, 2, 3], 4), ([4, 2, 3], 1),
    ([0, 0, 4], 1), ([1, 2, 4], 0), ([2, 3, 4], 2)]

/-! ### `RowLT` and `IsBOSSMatrix` -/

-- Ties between equal labels are broken by the last character.
example : RowLT (([3, 1, 2], 3) : List ℕ × ℕ) ([3, 1, 2], 4) := by decide
example : ¬ RowLT (([3, 1, 2], 4) : List ℕ × ℕ) ([3, 1, 2], 3) := by decide
example : ¬ RowLT (([3, 1, 2], 4) : List ℕ × ℕ) ([3, 1, 2], 4) := by decide
-- Labels compare from right to left: `412` precedes `123` because `214 < 321`.
example : RowLT (([4, 1, 2], 0) : List ℕ × ℕ) ([1, 2, 3], 0) := by decide
example : ¬ RowLT (([1, 2, 3], 0) : List ℕ × ℕ) ([4, 1, 2], 0) := by decide
-- The label comparison takes precedence over the last character.
example : RowLT (([3, 1, 2], 4) : List ℕ × ℕ) ([4, 1, 2], 0) := by
  unfold RowLT
  decide

example : IsBOSSMatrix 3 fig := by decide
-- Wrong order `K`.
example : ¬ IsBOSSMatrix 2 fig := by decide
-- A label shorter than `K`.
example : ¬ IsBOSSMatrix 3 [(([1, 2] : List ℕ), 0)] := by decide
-- Swapping rows `3` and `4` (the two rows of `GAC`) breaks the tie order.
example : ¬ IsBOSSMatrix 3 [([3, 1, 2], 4), ([3, 1, 2], 3)] := by decide
-- A left-to-right sorted list is not sorted right to left.
example : ¬ IsBOSSMatrix 3 [([1, 2, 3], 0), ([4, 1, 2], 0)] := by decide
-- A repeated row is not strictly increasing.
example : ¬ IsBOSSMatrix 1 [([1], 2), ([1], 2)] := by decide
example : IsBOSSMatrix 0 [(([] : List ℕ), 1), ([], 2)] := by decide

/-! ### Nodes, edges and the nodes of every order -/

example : IsNode fig [1, 2] := by decide
example : IsNode fig [] := by decide
example : IsNode fig [3, 1, 2] := by decide
-- `CT` ends the label `ACT` but begins no label: nodes are suffix classes, not prefix classes.
example : IsNode fig [2, 4] := by decide
example : ¬ IsNode fig [2, 1] := by decide
example : ¬ IsNode fig [0, 3, 1, 2] := by decide

example : HasEdge fig [1, 2] 3 := by decide
example : HasEdge fig [1, 2] 4 := by decide
example : ¬ HasEdge fig [1, 2] 1 := by decide
example : ¬ HasEdge fig [2, 1] 3 := by decide

-- The order-`3` node `ACG` is the interval `[8, 9]` of the source, rows `7` and `8` here.
example : ∀ (t : ℕ) (ht : t < fig.length), ([1, 2, 3] <:+ fig[t].1 ↔ 7 ≤ t ∧ t ≤ 8) := by
  decide
-- The order-`2` node `AC` is the interval `[4, 6]` of the source, rows `3` to `5` here.
example : ∀ (t : ℕ) (ht : t < fig.length), ([1, 2] <:+ fig[t].1 ↔ 3 ≤ t ∧ t ≤ 5) := by
  decide
-- The order-`1` node `C` is the interval `[4, 7]` of the source, rows `3` to `6` here.
example : ∀ (t : ℕ) (ht : t < fig.length), ([2] <:+ fig[t].1 ↔ 3 ≤ t ∧ t ≤ 6) := by
  decide
-- The order-`0` node is the whole matrix.
example : ∀ (t : ℕ) (ht : t < fig.length), (([] : List ℕ) <:+ fig[t].1 ↔ 0 ≤ t ∧ t ≤ 12) := by
  decide

/-! ### `shorter` and `longer` -/

example : shorter [3, 1, 2] 2 = [1, 2] := by decide
example : shorter [3, 1, 2] 2 ≠ [3, 1] := by decide
example : shorter [3, 1, 2] 0 = [] := by decide
example : shorter [3, 1, 2] 5 = [3, 1, 2] := by decide

-- `longer(AC, 3) = GAC, TAC` (Section 4 of the source).
example : longer fig [1, 2] 3 = {[3, 1, 2], [4, 1, 2]} := by decide
example : longer fig [1, 2] 3 ≠ {[3, 1, 2]} := by decide
example : longer fig [1, 2] 2 = {[1, 2]} := by decide
example : longer fig [1, 2] 1 = ∅ := by decide
-- The 9 nodes of order 2 and the 5 nodes of order 1 (Section 4 of the source).
example : longer fig [] 2 =
    {[0, 0], [3, 1], [4, 1], [1, 2], [4, 2], [2, 3], [0, 4], [2, 4], [3, 4]} := by decide
example : longer fig [] 1 = {[0], [1], [2], [3], [4]} := by decide
example : longer fig [] 0 = {[]} := by decide

/-! ### The navigation primitives -/

-- `forward(ACG, A) = CGA` (Section 3 of the source).
example : forward fig [1, 2, 3] 1 = some [2, 3, 1] := by decide
example : forward fig [1, 2, 3] 2 = none := by decide
-- Order 2: `forward(AC, G) = CG`.
example : forward fig [1, 2] 3 = some [2, 3] := by decide
example : forward fig [1, 2] 3 ≠ some [1, 2] := by decide
-- Order 1: the node `C` exists, but `G` has no edge labelled `C`.
example : forward fig [3] 2 = none := by decide
-- The edge `ACT → CT$` leads to no node, so `forward` is `none`.
example : forward fig [1, 2, 4] 0 = none := by decide
-- At order 1 the same `$`-edge leads to the node `$`.
example : forward fig [4] 0 = some [0] := by decide
-- Order 0: every letter of a last column leads back to the empty label.
example : forward fig [] 2 = some [] := by decide

-- `lastchar(ACG) = G` (Section 3 of the source).
example : lastchar [1, 2, 3] = some 3 := by decide
example : lastchar ([] : List ℕ) = none := by decide

-- `backward(CGA) = ACG, TCG` (Section 3 of the source).
example : backward fig [2, 3, 1] = {[1, 2, 3], [4, 2, 3]} := by decide
example : backward fig [2, 3, 1] ≠ {[1, 2, 3]} := by decide
-- Order 2: `backward(CG) = AC, TC`.
example : backward fig [2, 3] = {[1, 2], [4, 2]} := by decide
-- The dummy node `$$$` has no in-neighbour.
example : backward fig [0, 0, 0] = ∅ := by decide

/-! ### The query `maxlen` -/

-- `maxlen(AC, G)` may return `GAC` or `TAC`; `maxlen(AC, T) = GAC` (Section 4 of the source).
example : IsMaxlen fig [1, 2] (some 3) [3, 1, 2] := by decide
example : IsMaxlen fig [1, 2] (some 3) [4, 1, 2] := by decide
example : IsMaxlen fig [1, 2] (some 4) [3, 1, 2] := by decide
example : ¬ IsMaxlen fig [1, 2] (some 4) [4, 1, 2] := by decide
-- `ACG` has an edge labelled `T` but does not end with `AC`.
example : ¬ IsMaxlen fig [1, 2] (some 4) [1, 2, 3] := by decide
-- `maxlen(AC, A)` is `NULL`: no row label is an admissible answer.
example : ∀ r ∈ fig, ¬ IsMaxlen fig [1, 2] (some 1) r.1 := by decide
-- `maxlen(AC, *)` ignores the last character.
example : IsMaxlen fig [1, 2] none [4, 1, 2] := by decide
-- An answer must be a row label.
example : ¬ IsMaxlen fig [1, 2] none [0, 1, 2] := by decide

example : firstMaxlen fig [1, 2] (some 3) = some [3, 1, 2] := by decide
example : firstMaxlen fig [1, 2] (some 4) = some [3, 1, 2] := by decide
example : firstMaxlen fig [1, 2] (some 1) = none := by decide
example : firstMaxlen fig [4, 2] none = some [3, 4, 2] := by decide

/-- A one-row matrix used to exhibit a `maxlen` choice function by hand. -/
def one : List (List ℕ × ℕ) := [([1], 2)]

/-- The choice function answering `[1]` whenever `[1]` is admissible. -/
def oneMx (u : List ℕ) (c : Option ℕ) : Option (List ℕ) :=
  if IsMaxlen one u c [1] then some [1] else none

theorem isMaxlenFn_oneMx : IsMaxlenFn one oneMx := by
  intro u c
  refine ⟨fun β hβ => ?_, fun h β hβ => ?_⟩
  · unfold oneMx at hβ
    split_ifs at hβ with h
    · cases hβ
      exact h
    · cases hβ
  · unfold oneMx at h
    split_ifs at h with h'
    obtain ⟨hu, r, hr, hrβ, hc⟩ := hβ
    simp only [one, List.mem_singleton] at hr
    subst hr
    subst hrβ
    exact h' ⟨hu, ([1], 2), List.mem_singleton_self _, rfl, hc⟩

-- A choice function that always answers `NULL` violates the specification.
example : ¬ IsMaxlenFn fig fun _ _ => none := by
  intro h
  exact (h [] none).2 rfl [0, 0, 0] (by decide)

-- A choice function that answers a word that is no row label violates the specification.
example : ¬ IsMaxlenFn fig fun _ _ => some [9] := by
  intro h
  exact absurd ((h [] none).1 [9] rfl) (by decide)

/-! ### The padding conditions -/

example : HasTargets fig 1 := by decide
example : HasTargets fig 2 := by decide
example : HasTargets fig 3 := by decide
example : HasTargets fig 4 := by decide
-- The row `ACT $` has no target `CT$`.
example : ¬ HasTargets fig 0 := by decide

example : HasSources fig [3] := by decide
example : HasSources fig [1, 2] := by decide
example : HasSources fig [2, 3, 1] := by decide
-- The row label `$$$` has no in-neighbour.
example : ¬ HasSources fig [0] := by decide
example : ¬ HasSources fig [] := by decide
-- The only row `([0, 1], 2)` leads to `[1, 2]`, not to its own label `[0, 1]`.
example : ¬ HasSources [(([0, 1] : List ℕ), 2)] [1] := by decide

/-! ### The reduction on the running example -/

-- `forward(AC, G) = shorter(forward(maxlen(AC, G), G), 2)`.
example : forward fig [1, 2] 3 =
    (firstMaxlen fig [1, 2] (some 3)).bind fun β => (forward fig β 3).map (shorter · 2) :=
  forward_eq_bind_maxlen (K := 3) (by decide) (by decide) (by decide) (isMaxlenFn_firstMaxlen _)

-- Without `HasTargets`, the identity fails: `forward(T, $) = $` but `forward(ACT, $)` is `NULL`.
example : forward fig [4] 0 ≠
    (firstMaxlen fig [4] (some 0)).bind fun β => (forward fig β 0).map (shorter · 1) := by
  decide

example : lastchar [4, 2] = (firstMaxlen fig [4, 2] none).bind lastchar :=
  lastchar_eq_bind_maxlen (isMaxlenFn_firstMaxlen _) (by decide) (by decide)

-- `backward(CG)` through `longer` and `maxlen`.
example : backward fig [2, 3] = ((longer fig [2, 3] 3).biUnion fun w =>
    ((firstMaxlen fig w none).map (backward fig)).getD ∅).image (shorter · 2) :=
  backward_eq_image_maxlen (K := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (isMaxlenFn_firstMaxlen _)

-- The same identity evaluated directly.
example : ((longer fig [2, 3] 3).biUnion fun w =>
    ((firstMaxlen fig w none).map (backward fig)).getD ∅).image (shorter · 2) =
      {[1, 2], [4, 2]} := by
  decide

-- The row bound: 13 rows, 11 labels, alphabet of 5 letters.
example : fig.length ≤ 5 * (fig.map Prod.fst).toFinset.card := by decide
example : (fig.map Prod.fst).toFinset.card = 11 := by decide

end CSLibExtTest.Bioinformatics.Assembly.VariableOrderDeBruijn
