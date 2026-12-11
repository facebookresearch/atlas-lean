/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.OmnitigYIntersection
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the Y-intersection property of omnitigs

`yG` has two nodes and three arcs: `e₀ : 0 → 1` (a join arc), its sibling `e₁ : 0 → 1`, and
`e₂ : 1 → 0`, as in the tests of the extension property. Every hypothesis of
`isOmnitig_yIntersection` holds for the omnitig `[e₀, e₂, e₁]`, with `f = e₀`, `W = [e₂]` and
`g = e₁`: `yG` is strongly connected and not a single closed path, `e₁` is a split arc (`e₀` has
the same tail), and `[e₂]` is a path with no join arc and no split arc. The first item rules out
`[e₀, e₂, e₀]`, and the second rules out `[e₁, e₂, e₁]`. Axiom audit follows.
-/

namespace Cslib.Bioinformatics.Assembly.Omnitig.YIntersectionTests

/-- The test multigraph `yG`: `e₀ : 0 → 1`, `e₁ : 0 → 1`, `e₂ : 1 → 0`. -/
def yG : Multigraph (Fin 2) (Fin 3) where
  src e := if e = 2 then 1 else 0
  tgt e := if e = 2 then 0 else 1

/-- `yG` is strongly connected. -/
theorem strongly_connected_yG : ∀ u v : Fin 2, ∃ p, WalkFrom yG u v p := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact ⟨[], rfl⟩
  · exact ⟨[0], by simp [WalkFrom, yG]⟩
  · exact ⟨[2], by simp [WalkFrom, yG]⟩
  · exact ⟨[], rfl⟩

/-- `e₀` is a join arc of `yG`: `e₁` has the same head. -/
theorem join_e₀ : ∃ f', f' ≠ (0 : Fin 3) ∧ yG.tgt f' = yG.tgt 0 :=
  ⟨1, by decide, by simp [yG]⟩

/-- `e₁` is a split arc of `yG`: `e₀` has the same tail. -/
theorem split_e₁ : ∃ g', g' ≠ (1 : Fin 3) ∧ yG.src g' = yG.src 1 :=
  ⟨0, by decide, by simp [yG]⟩

/-- `yG` is not a single closed path: `e₀` and `e₁` have the same head. -/
theorem not_closedPath_yG : ¬ ∃ C, IsPath yG C ∧ IsCircularCovering yG C :=
  not_exists_isPath_isCircularCovering yG join_e₀

/-- `[e₀, e₂]` is an omnitig of `yG`: every arc out of `1` is `e₂`. -/
theorem isOmnitig_e₀_e₂ : IsOmnitig yG [0, 2] := by
  refine ⟨by simp, by simp [IsWalk, yG], ?_⟩
  intro i j hi hij hj p hp f₁ hf₁ l hl hsrc htgt hf₁ne hlne
  obtain rfl : j = 1 := by simp at hj; omega
  have hf₁2 : f₁ = 2 := by
    revert hsrc
    fin_cases f₁ <;> simp [yG]
  exact hf₁ne (by simp [hf₁2])

/-- `[e₀, e₂, e₁]` is an omnitig of `yG`, by part 1b of the extension property. -/
theorem isOmnitig_e₀_e₂_e₁ : IsOmnitig yG [0, 2, 1] := by
  have h := (isOmnitig_extension_property yG strongly_connected_yG join_e₀
    isOmnitig_e₀_e₂).2.1 (by simp [yG]) 1
  refine h ⟨by decide, by simp [yG], ⟨[], by simp [WalkFrom, yG], by simp⟩, ?_⟩
  intro g' hg' hsrc _
  revert hg' hsrc
  fin_cases g' <;> simp [yG]

/-- `[e₂]` is a path of `yG`. -/
theorem isPath_e₂ : IsPath yG [2] :=
  ⟨by simp, by simp [IsWalk], by simp, by simp⟩

/-- No arc of `[e₂]` is a join arc: only `e₂` enters `0`. -/
theorem joinFree_e₂ : ∀ e ∈ [(2 : Fin 3)], ∀ e', yG.tgt e' = yG.tgt e → e' = e := by
  intro e he e' h
  rw [List.mem_singleton] at he
  subst he
  revert h
  fin_cases e' <;> simp [yG]

/-- No arc of `[e₂]` is a split arc: only `e₂` leaves `1`. -/
theorem splitFree_e₂ : ∀ e ∈ [(2 : Fin 3)], ∀ e', yG.src e' = yG.src e → e' = e := by
  intro e he e' h
  rw [List.mem_singleton] at he
  subst he
  revert h
  fin_cases e' <;> simp [yG]

/-- The first item: `e₀` replaces the split arc `e₁` in no omnitig `[e₀, e₂, ·]`. -/
theorem not_isOmnitig_e₀_e₂_e₀ : ¬ IsOmnitig yG [0, 2, 0] :=
  (isOmnitig_yIntersection yG strongly_connected_yG not_closedPath_yG (f := 0) (W := [2])
    (g := 1) join_e₀ split_e₁ isOmnitig_e₀_e₂_e₁).1 (Or.inr isPath_e₂) joinFree_e₂ 0
    (by simp [yG]) (by decide)

/-- The second item: `e₁` replaces the join arc `e₀` in no omnitig `[·, e₂, e₁]`. -/
theorem not_isOmnitig_e₁_e₂_e₁ : ¬ IsOmnitig yG [1, 2, 1] :=
  (isOmnitig_yIntersection yG strongly_connected_yG not_closedPath_yG (f := 0) (W := [2])
    (g := 1) join_e₀ split_e₁ isOmnitig_e₀_e₂_e₁).2 (Or.inr isPath_e₂) splitFree_e₂ 1
    (by simp [yG]) (by decide)

end Cslib.Bioinformatics.Assembly.Omnitig.YIntersectionTests

/-! ## Axiom audit -/

#print axioms Cslib.Bioinformatics.Assembly.Omnitig.isOmnitig_yIntersection
