/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.TreeProgressMeasure

/-!
# Tests for ordered trees and progress measures

* The tree `[[•], [•, •]]` of height `2` (`d = 4`) has the leaves `[0, 0]`, `[1, 0]` and `[1, 1]`,
  from left to right. Its relations `◁_p` are those of Fearnley and Fijalkow's Figure 2.8: the
  leaves `ℓ₂ ◁₁ ℓ₃`, `ℓ₂ ◁₂ ℓ₃`, `ℓ₃ ◁₂ ℓ₂`, `ℓ₁ ◁₃ ℓ₂` and `ℓ₁ ◁₂ ℓ₂`, while `ℓ₃ ◁₁ ℓ₂` and
  `ℓ₂ ◁₃ ℓ₃` fail and `◁₄` relates any two leaves; `⊤` is above every leaf.
* `δ_t(ℓ₃, 1) = ⊤`, as no leaf lies strictly to the right of `ℓ₃`.
* For the one-position game with a self-loop of priority `2`, the leaf of `[•]` is a progress
  measure, so a pre-fixed point of the progress operator; with priority `1`, every progress
  measure is `⊤`, and the constant map `⊤` is one.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.TreeProgressMeasureTests

open Cslib.Games Cslib.UniversalTreeWanted

/-- The tree `[[•], [•, •]]`, of height `2`. -/
abbrev fig : Tree := .node [.node [.leaf], .node [.leaf, .leaf]]

example : HasHeight fig 2 :=
  .node (by simp) fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact .node (by simp) fun u hu => by
        simp only [List.mem_singleton] at hu
        subst hu
        exact .leaf
    · exact .node (by simp) fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact .leaf

/-- Its leaves, as direction lists from the root down, from left to right. -/
theorem fig_leafPaths : fig.leafPaths = [[0, 0], [1, 0], [1, 1]] := by
  simp [Tree.leafPaths, Tree.leafPathsFrom]

/-- The leaf `ℓ₁ = [0, 0]`. -/
abbrev ℓ₁ : fig.Leaf := ⟨[0, 0], by simp [fig_leafPaths]⟩
/-- The leaf `ℓ₂ = [1, 0]`. -/
abbrev ℓ₂ : fig.Leaf := ⟨[1, 0], by simp [fig_leafPaths]⟩
/-- The leaf `ℓ₃ = [1, 1]`. -/
abbrev ℓ₃ : fig.Leaf := ⟨[1, 1], by simp [fig_leafPaths]⟩

/-- The leaves are ordered from left to right. -/
example : ℓ₁ < ℓ₂ ∧ ℓ₂ < ℓ₃ := by decide

/-- The relations of Fearnley and Fijalkow's Figure 2.8. -/
example : fig.LeafRel 2 1 ℓ₂ ℓ₃ ∧ fig.LeafRel 2 2 ℓ₂ ℓ₃ ∧ fig.LeafRel 2 2 ℓ₃ ℓ₂ ∧
    fig.LeafRel 2 3 ℓ₁ ℓ₂ ∧ fig.LeafRel 2 2 ℓ₁ ℓ₂ := by
  simp only [Tree.leafRel_coe_coe]
  decide

/-- `◁₁` is strict, and `◁₃` compares only the first direction, strictly. -/
example : ¬ fig.LeafRel 2 1 ℓ₃ ℓ₂ ∧ ¬ fig.LeafRel 2 3 ℓ₂ ℓ₃ ∧ ¬ fig.LeafRel 2 1 ℓ₂ ℓ₂ := by
  simp only [Tree.leafRel_coe_coe]
  decide

/-- `◁₄`, for `d = 4`, relates any two leaves, even from right to left. -/
example : fig.LeafRel 2 4 ℓ₃ ℓ₁ := by
  simp only [Tree.leafRel_coe_coe]
  decide

/-- `⊤` is above every leaf for every `◁_p`, and above itself, but no leaf is above `⊤`. -/
example (p : ℕ) : fig.LeafRel 2 p ℓ₃ ⊤ ∧ fig.LeafRel 2 p ⊤ ⊤ ∧ ¬ fig.LeafRel 2 p ⊤ ℓ₁ :=
  ⟨fig.leafRel_top 2 p _, fig.leafRel_top 2 p _, fig.not_leafRel_top_coe 2 p _⟩

/-- No leaf is strictly to the right of `ℓ₃`. -/
theorem not_leafRel_ℓ₃ (ℓ : fig.Leaf) : ¬ fig.LeafRel 2 1 ℓ₃ ℓ := by
  obtain ⟨l, hl⟩ := ℓ
  rw [Tree.leafRel_coe_coe]
  change ¬ Tree.TruncRel 2 1 [1, 1] l
  rw [fig_leafPaths] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> decide

/-- So `δ_t(ℓ₃, 1) = ⊤`. -/
example : fig.leafStep 2 ℓ₃ 1 = ⊤ := by
  have hrel := fig.leafRel_leafStep 2 ℓ₃ 1
  induction h : fig.leafStep 2 ℓ₃ 1 using WithTop.recTopCoe with
  | top => rfl
  | coe ℓ => exact absurd (h ▸ hrel) (not_leafRel_ℓ₃ ℓ)

/-- The one-position game whose position belongs to `owner`, with a self-loop and priority `p`. -/
def loopGame (owner : Player) (p : ℕ) : ParityGame Unit where
  owner _ := owner
  Move _ _ := True
  priority _ := p
  serial _ := ⟨(), trivial⟩

/-- The tree `[•]`, of height `1`, and its leaf `[0]`. -/
abbrev one : Tree := .node [.leaf]

/-- The leaf `[0]` of `[•]`. -/
abbrev leaf₀ : one.Leaf := ⟨[0], by simp [Tree.leafPaths, Tree.leafPathsFrom]⟩

/-- The map from the one position to the leaf `[0]`. -/
abbrev toLeaf₀ : Unit → WithTop one.Leaf := fun _ => (leaf₀ : WithTop one.Leaf)

/-- With priority `2`, the map to the leaf `[0]` is a progress measure for Eve's self-loop. -/
theorem even_loop_progress : (loopGame .even 2).IsTreeProgressMeasure one 1 toLeaf₀ := by
  intro u
  refine ⟨fun _ => ⟨(), trivial, ?_⟩, fun h => by simp [loopGame] at h⟩
  simp only [loopGame, toLeaf₀, Tree.leafRel_coe_coe]
  decide

/-- So it is a pre-fixed point of the progress operator. -/
example : (loopGame .even 2).treeProgressOperator one 1 toLeaf₀ ≤ toLeaf₀ :=
  ((loopGame .even 2).isTreeProgressMeasure_iff_le_and_monotone one 1).1 _ |>.mp
    even_loop_progress

/-- With priority `1`, every progress measure over `[•]` maps the position to `⊤`. -/
example (μ : Unit → WithTop one.Leaf) (hμ : (loopGame .even 1).IsTreeProgressMeasure one 1 μ) :
    μ () = ⊤ := by
  obtain ⟨⟨⟩, -, hrel⟩ := (hμ ()).1 rfl
  induction h : μ () using WithTop.recTopCoe with
  | top => rfl
  | coe ℓ =>
    rw [h] at hrel
    obtain ⟨l, hl⟩ := ℓ
    simp only [loopGame, Tree.leafRel_coe_coe] at hrel
    simp only [Tree.leafPaths, Tree.leafPathsFrom, List.map_cons, List.map_nil, List.append_nil,
      List.mem_singleton] at hl
    subst hl
    exact absurd hrel (by decide)

/-- The constant map `⊤` is a progress measure, there as everywhere. -/
example : (loopGame .even 1).IsTreeProgressMeasure one 1 fun _ => ⊤ :=
  fun _ => ⟨fun _ => ⟨(), trivial, one.leafRel_top 1 1 _⟩, fun h => by simp [loopGame] at h⟩

/-- The progress operator is monotone. -/
example : Monotone ((loopGame .odd 3).treeProgressOperator fig 2) :=
  ((loopGame .odd 3).isTreeProgressMeasure_iff_le_and_monotone fig 2).2

#print axioms Cslib.Games.ParityGame.isTreeProgressMeasure_iff_le_and_monotone

end CSLibExtTest.Computability.Games.TreeProgressMeasureTests
