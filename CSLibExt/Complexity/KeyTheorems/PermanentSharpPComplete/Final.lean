/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Assembly
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.QueryPerm
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairTop
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.FrameMachine
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Answer
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Stats
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Slice

/-!
# `#P`-completeness of the permanent from its four ingredients

`sharpPComplete_permBody_of`: the permanent function is `#P`-complete given its membership in
`#P`, a parsimonious reduction of every `#P` function to dense CNF formulas, a grid rule whose
0-1 matrix has permanent congruent to `4 ^ numLits φ * satCount V φ` modulo `2 ^ k` for
`k = 2 numLits φ + V + 1`, and a polynomial-time map writing the items of that grid matrix. The
query is written by the three emitter stages; one oracle query suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory Cslib.Complexity.DenseSAT Grid

theorem emitter_spec (G : GridRule) (itemsMap : List Bool → List Bool)
    (hItφ : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      itemsMap (encodeCNF φ) = itemsBits (G.items φ φ.length V (GridRule.ladderLen φ V)))
    (φ : CNF) (V : ℕ) (hφ : φ ≠ []) (hV : ∀ c ∈ φ, c.length = V) :
    (frameMap ∘ (fun x => pairStage G.pairRule (parseItems G.descBound x)) ∘ itemsMap)
      (encodeCNF φ) = G.query φ φ.length V (GridRule.ladderLen φ V) := by
  simp only [Function.comp_apply, hItφ φ V hφ hV,
    parseItems_itemsBits _ _ (G.items_desc_le φ _ _ _), G.pairStage_items,
    frameMap_unary_append, G.frame_pairStage_items]

/-- **`#P`-completeness of the permanent from its ingredients.** -/
theorem sharpPComplete_permBody_of (hmem : permBody ∈ SharpP)
    (hred : ∀ g ∈ SharpP, ∃ red : List Bool → List Bool, IsPolyTime red ∧ ∀ x,
      ∃ (φ : CNF) (V : ℕ), red x = encodeCNF φ ∧ φ ≠ [] ∧ (∀ c ∈ φ, c.length = V) ∧
        satCount V φ = g x)
    (G : GridRule)
    (hG : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      (∑ σ : Equiv.Perm (Fin (G.size φ.length V (GridRule.ladderLen φ V))),
        ∏ i : Fin (G.size φ.length V (GridRule.ladderLen φ V)),
          (if G.entry φ φ.length V (GridRule.ladderLen φ V) i (σ i) then 1 else 0)) %
            2 ^ GridRule.ladderLen φ V =
              (4 ^ numLits φ * satCount V φ) % 2 ^ GridRule.ladderLen φ V)
    (itemsMap : List Bool → List Bool) (hIt : IsPolyTime itemsMap)
    (hItφ : ∀ (φ : CNF) (V : ℕ), φ ≠ [] → (∀ c ∈ φ, c.length = V) →
      itemsMap (encodeCNF φ) = itemsBits (G.items φ φ.length V (GridRule.ladderLen φ V))) :
    SharpPComplete permBody := by
  refine sharpPComplete_of_parts permBody hmem hred
    (frameMap ∘ (fun x => pairStage G.pairRule (parseItems G.descBound x)) ∘ itemsMap)
    ((hIt.comp (PairMachine.isPolyTime_pairStage G.pairRule)).comp isPolyTime_frameMap) ?_
    Oracle.stats Oracle.isPolyTime_stats Oracle.stats_encodeCNF Oracle.firstAns
    (fun q a => rfl) Oracle.isPolyTime_firstAns Oracle.isPolyTime_historyInput
    Oracle.slice Oracle.isPolyTime_slice Oracle.slice_mask
  intro φ V hφ hV
  rw [emitter_spec G itemsMap hItφ φ V hφ hV, permBody_query]
  have h := hG φ V hφ hV
  rwa [show GridRule.ladderLen φ V = 2 * numLits φ + (V + 1) by
    simp [GridRule.ladderLen]; omega] at h

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
