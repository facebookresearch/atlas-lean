/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ZeroForcingTreePaths
public import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs

/-! # Induced path covers and the labeled zero-forcing problem -/

namespace SimpleGraph.ForcingPaths
open Finset
open MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber (Forced)

/-- **Closure agrees with the labeled graph forcing API.** An initial set wins exactly
when every vertex is derivable using `Forced.init` and `Forced.force` on that same graph.

Source: Row, [§1, p. 277](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=2); the closure equivalence is proved here. -/
public theorem wins_iff_forced {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Wins H S ↔ ∀ x, Forced H S x := by
  classical
  constructor
  · intro win; let B := univ.filter (Forced H S)
    have mem (x) : x ∈ B ↔ Forced H S x := by simp [B]
    have eq := win B (fun x m => (mem x).mpr (Forced.init m)) (fun _ u _ e h =>
      (mem _).mpr (Forced.force ((mem _).mp u) e (fun w uw ne => (mem _).mp (h w uw ne))))
    intro x; exact (mem x).mp (eq ▸ mem_univ x)
  · intro all B sub closed; apply eq_univ_of_forall; intro x; induction all x with
    | init m => exact sub m
    | force _ adj _ act rest => exact closed _ act _ adj rest

/-- **Forest path covers solve the finite labeled forcing feasibility predicate.** For
the same vertex count, edge list and budget as the existing graph-coloring encoding,
existence of a zero forcing set of size at most `K` is exactly existence of an induced
path cover with at most `K` paths, when the encoded graph is a forest. This is not a
claim about the general graph decision problem's complexity.

Source: Row, [§1, p. 278](https://msp.org/involve/2011/4-3/involve-v4-n3-p06-p.pdf#page=3), for the tree equality; the bridge to the labeled feasibility predicate is derived here. -/
public theorem feasible_iff_cover
    (i : MetaMathlibExt.Complexity.NPComplete.GraphColoring.GraphColoringInstance)
    (forest : (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph i).IsAcyclic) :
    MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber.ZeroForcingNumberFeasible i ↔
      ∃ k ≤ i.2.2, HasCover (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph i) k := by
  let H := MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph i
  constructor
  · rintro ⟨S, le, h⟩; exact ⟨S.card, le, hasCover_of_wins H S ((wins_iff_forced H S).mpr h)⟩
  · rintro ⟨k, le, h⟩; obtain ⟨S, eq, w⟩ := (cover_iff_wins H forest k).mp h
    exact ⟨S, eq.trans_le le, (wins_iff_forced H S).mp w⟩

end SimpleGraph.ForcingPaths
