/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit
public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeCount

/-!
# The original RF rank predicate as a scan over vertex rows

A decoded rank table needs one test per vertex, using the original default
rules. Once the edge list has been checked, the explicit length is the
required graph edge count. This lemma does not change how an invalid root
or malformed frame is handled.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **Check one original rank and parent row.** The unchanged raw audit defaults are used
for both the rank and parent lookups.

Source: derived here. -/
def RawRankRow (t : TreeCode) (root : Fin t.1.length) (ranks parents : List ℕ)
    (v : Fin t.1.length) : Prop :=
  let parent := audParent root parents v
  ranks.getD v.val 0 < t.1.length ∧ (v = root ∨
    ((graph t).Adj v parent ∧ ranks.getD parent.val 0 < ranks.getD v.val 0))

/-- **The raw shape test is its original edge count and all original rank rows.**

Source: derived here. -/
theorem treeShape_iff_rawRankRows (t : TreeCode) (hSimple : SimpleEdgeList t)
    (root : Fin t.1.length) (ranks parents : List ℕ) :
    IsTreeShape t root (fun v => ranks.getD v.val 0) (audParent root parents) ↔
      t.2.length + 1 = t.1.length ∧ ∀ v, RawRankRow t root ranks parents v := by
  constructor
  · intro h
    refine ⟨?_, fun v => ⟨h.depth_bound v, ?_⟩⟩
    · simpa only [card_edgeFinset_eq_length_of_simple t hSimple] using h.edges
    · by_cases hv : v = root
      · exact Or.inl hv
      · exact Or.inr (h.parent_step v hv)
  · rintro ⟨hc, h⟩
    refine ⟨fun v => (h v).1, fun v hv => (h v).2.resolve_left hv, ?_⟩
    simpa only [card_edgeFinset_eq_length_of_simple t hSimple] using hc

/-- **Decoding a valid-root record preserves all original rank and parent lookups.**

Source: derived here. -/
theorem decodeTreeAudit_of_root_lt (t : TreeCode) (d : RawTreeAudit) (h : d.1 < t.1.length) :
    decodeTreeAudit t d = some ⟨⟨d.1, h⟩, fun v => d.2.1.getD v.val 0,
      audParent ⟨d.1, h⟩ d.2.2.1, audMask d.2.2.2⟩ := by
  unfold decodeTreeAudit
  rw [dite_eq_left h]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
