/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# Contracting paths through unretained vertices of an arborescence
-/

@[expose] public section

namespace Digraph

variable {V : Type*} (G : Digraph V) (K : V → Prop)

/-- The digraph on vertices satisfying `K`, joining two of them when a nonempty directed path
between them has no internal vertex satisfying `K` (the witnessing walk may repeat vertices
in a cyclic digraph). No finiteness or degree assumption is needed.

Sources: Derived here from the path suppression used by Kannan and Wheeler (2012),
“Definition of phylogenetic networks”. -/
def suppressThrough : Digraph {v // K v} where
  Adj u v := ∃ t, G.Adj u.val t ∧ Relation.ReflTransGen (fun a b => ¬ K a ∧ G.Adj a b) t v.val

private abbrev Segment (u v : V) :=
  ∃ t, G.Adj u t ∧ Relation.ReflTransGen (fun a b => ¬ K a ∧ G.Adj a b) t v

private lemma segment_last {u v : V} (e : Segment G K u v) :
    ∃ p, G.Adj p v ∧ (p = u ∨ (¬ K p ∧ Segment G K u p)) := by
  obtain ⟨t, h, path⟩ := e
  rcases path.cases_tail with rfl | ⟨p, hp, hlast⟩
  · exact ⟨u, h, Or.inl rfl⟩
  · exact ⟨p, hlast.2, Or.inr ⟨hlast.1, t, h, hp⟩⟩

/-- A directed walk between two retained vertices induces a walk in the digraph obtained
by contracting stretches of unretained vertices, for every digraph and retention predicate.

Sources: Derived here from splitting a walk at its retained vertices. -/
theorem reach_suppressThrough (u v : {w // K w}) (h : Relation.ReflTransGen G.Adj u.val v.val) :
    Relation.ReflTransGen (G.suppressThrough K).Adj u v := by
  have lift (w : V) (hw : Relation.ReflTransGen G.Adj u.val w) :
      ∃ a : {w // K w}, Relation.ReflTransGen (G.suppressThrough K).Adj u a ∧
        (w = a.val ∨ (¬ K w ∧ Segment G K a.val w)) := by
    induction hw with
    | refl => exact ⟨u, .refl, Or.inl rfl⟩
    | @tail p w _ edge ih =>
      obtain ⟨a, ha, hrest⟩ := ih
      have seg : Segment G K a.val w := by
        rcases hrest with rfl | ⟨hn, t, ht, hp⟩
        · exact ⟨w, edge, .refl⟩
        · exact ⟨t, ht, hp.tail ⟨hn, edge⟩⟩
      by_cases hk : K w
      · exact ⟨⟨w, hk⟩, ha.tail seg, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inr ⟨hk, seg⟩⟩
  obtain ⟨a, ha, he | ⟨hn, _⟩⟩ := lift v.val h
  · exact (Subtype.ext he : v = a) ▸ ha
  · exact (hn v.property).elim

private lemma segment_source_unique (unique : ∀ {a b w}, G.Adj a w → G.Adj b w → a = b)
    {a b w : V} (ka : K a) (kb : K b) (e : Segment G K a w) (e' : Segment G K b w) : a = b := by
  obtain ⟨t, hat, path⟩ := e
  induction path with
  | refl =>
    obtain ⟨p, hp, rfl | ⟨hn, _⟩⟩ := segment_last G K e'
    · exact unique hat hp
    · exact (hn (unique hat hp ▸ ka)).elim
  | tail _ h ih =>
    obtain ⟨p, hp, he | ⟨_, hseg⟩⟩ := segment_last G K e'
    · exact (h.1 ((unique h.2 hp).trans he ▸ kb)).elim
    · exact ih ((unique h.2 hp).symm ▸ hseg)

/-- Retaining the root and any subset of the other vertices of a rooted tree and joining
successive retained vertices on directed paths produces a rooted tree on that subset.
This includes the tree consisting of the root alone and does not require finiteness.

Sources: Derived here from the rooted-tree criterion and uniqueness of parents. -/
theorem IsRootedTree.suppressThrough {r : V} (h : G.IsRootedTree r) (kr : K r) :
    (G.suppressThrough K).IsRootedTree ⟨r, kr⟩ := by
  obtain ⟨root, parent, reach⟩ := Digraph.isRootedTree_iff.mp h
  have uniq {a b w} (ha : G.Adj a w) (hb : G.Adj b w) : a = b := by
    have ne : w ≠ r := fun e => root a (e ▸ ha)
    obtain ⟨_, _, hu⟩ := parent w ne
    exact (hu a ha).trans (hu b hb).symm
  have allReach (v : {v // K v}) := G.reach_suppressThrough K ⟨r, kr⟩ v (reach v.val)
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨?_, ?_, allReach⟩
  · intro a e
    obtain ⟨p, hp, _⟩ := segment_last G K e
    exact root p hp
  · intro v ne
    obtain hvr | ⟨p, _, e⟩ := (allReach v).cases_tail
    · exact (ne hvr).elim
    · refine ⟨p, e, fun q eq => Subtype.ext ?_⟩
      exact segment_source_unique G K uniq q.property p.property eq e

end Digraph
