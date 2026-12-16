/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAuditSpec
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackEndpoints
public import Mathlib.Data.List.Nodup

/-!
# Use one canonical word for either orientation of an edge

A repeated unordered edge becomes a repeated canonical key. The key is
also sufficient for all subsequent adjacency queries, but does not modify
the graph constructed by the original decision language.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **Order the endpoints of the edge key.** This only normalizes how a verifier compares edges.

Source: derived here. -/
def undirectedEdgeKey (e : ℕ × ℕ) : ℕ × ℕ := if e.1 ≤ e.2 then e else e.swap

/-- **Two edge keys agree exactly up to orientation.**

Source: derived here. -/
theorem undirectedEdgeKey_eq_iff (x y : ℕ × ℕ) :
    undirectedEdgeKey x = undirectedEdgeKey y ↔ x = y ∨ y = x.swap := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  change (if a ≤ b then (a, b) else (b, a)) = (if c ≤ d then (c, d) else (d, c)) ↔
    (a, b) = (c, d) ∨ (c, d) = (b, a)
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d <;> simp [hab, hcd] <;> omega

/-- **The edge-list checks are endpoint bounds and uniqueness of canonical keys.**

Source: derived here. -/
theorem simpleEdgeList_iff_distinct_keys (t : TreeCode) :
    SimpleEdgeList t ↔ EndpointsInRange t.1.length t.2 ∧ (t.2.map undirectedEdgeKey).Nodup := by
  constructor
  · rintro ⟨hnd, h⟩
    refine ⟨fun e he => ⟨(h e he).1, (h e he).2.1, (h e he).2.2.1⟩, ?_⟩
    apply hnd.map_on
    intro x hx y hy he
    rcases (undirectedEdgeKey_eq_iff x y).mp he with hxy | rfl
    · exact hxy
    · exact ((h x hx).2.2.2 hy).elim
  · rintro ⟨hr, hn⟩
    refine ⟨hn.of_map undirectedEdgeKey, fun x hx => ?_⟩
    obtain ⟨h₀, h₁, hne⟩ := hr x hx
    refine ⟨h₀, h₁, hne, fun hy => ?_⟩
    have hk : undirectedEdgeKey x = undirectedEdgeKey x.swap :=
      (undirectedEdgeKey_eq_iff _ _).mpr (Or.inr rfl)
    have he : x = x.swap := List.inj_on_of_nodup_map hn hx hy hk
    exact hne (congrArg Prod.fst he)

/-- **A canonical key lookup answers adjacency in the original input graph.**

Source: derived here. -/
theorem graph_adj_iff_key_mem (t : TreeCode) (u v : Fin t.1.length) :
    (graph t).Adj u v ↔ u ≠ v ∧
      undirectedEdgeKey (u.val, v.val) ∈ t.2.map undirectedEdgeKey := by
  change (SimpleGraph.fromRel (fun a b : Fin t.1.length => (a.val, b.val) ∈ t.2)).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  apply and_congr_right
  intro _
  constructor
  · rintro (h | h)
    · exact List.mem_map.mpr ⟨(u.val, v.val), h, rfl⟩
    · exact List.mem_map.mpr ⟨(v.val, u.val), h,
        (undirectedEdgeKey_eq_iff (u.val, v.val) (v.val, u.val)).mpr (Or.inr rfl) |>.symm⟩
  · intro h
    obtain ⟨e, he, hk⟩ := List.mem_map.mp h
    rcases (undirectedEdgeKey_eq_iff (u.val, v.val) e).mp hk.symm with heq | heq
    · exact Or.inl (heq.symm ▸ he)
    · rw [heq] at he
      exact Or.inr he

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
