/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.TreeOfBlobs

@[expose] public section

open Graph Domains.Biology.Phylogenetics.TreeOfBlobs

namespace WantedExt.Biology.BQuartetInferenceWanted

/-- The union of the directed root-to-leaf paths ending at taxa in `S`, with directions
forgotten. Edges retain their identities, including parallel edges. -/
def taxonRestrictionGraph {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (S : Set X) : Graph V E :=
  N.toGraph.induce {v | ∃ x ∈ S, Relation.ReflTransGen N.toDigraph.Adj v (N.leaf x)}

/-- The selected leaf's vertex in the reduced tree of blobs of the path union. -/
noncomputable def restrictionTaxonVertex {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (S : Set X) (x : X) (hx : x ∈ S) :
    {B // ((taxonRestrictionGraph N S).treeOfBlobs.neighborSet B).ncard ≠ 2} := by
  let G := taxonRestrictionGraph N S
  have hmem : N.leaf x ∈ V(G) := ⟨x, hx, .refl⟩
  refine ⟨G.blobOf hmem, ?_⟩
  change (G.treeOfBlobs.neighborSet (G.blobOf hmem)).ncard ≠ 2
  have hedge : ∀ e f y z, G.IsLink e (N.leaf x) y →
      G.IsLink f (N.leaf x) z → e = f := by
    intro e f y z he hf
    have het : N.tgt e = N.leaf x := by
      rcases he.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact False.elim (N.src_ne_leaf x e h)
      · exact h
    have hft : N.tgt f = N.leaf x := by
      rcases hf.1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact False.elim (N.src_ne_leaf x f h)
      · exact h
    obtain ⟨e₀, -, hu⟩ := N.existsUnique_tgt_eq_leaf x
    exact (hu e het).trans (hu f hft).symm
  have hloop : ∀ e, ¬ G.IsLoopAt e (N.leaf x) := by
    intro e he
    rcases he.1 with ⟨h, -⟩ | ⟨h, -⟩
    all_goals exact N.src_ne_leaf x e h
  have h := Graph.subsingleton_neighborSet_treeOfBlobs _ (Graph.mem_blobOf hmem)
    hedge hloop
  have := (Set.ncard_le_one_iff h.finite).2 fun ha hb ↦ h ha hb
  omega

/-- On the four-taxon path union, the reduced tree of blobs is either unresolved, or
resolved with `a` and `e` in different cherries. Suppression of subdivision vertices and
removal of the part above the lowest stable ancestor preserve its displayed taxon pairings. -/
noncomputable def InducedBOrSeparated {X V E : Type*} [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (a b c e : X) : Prop :=
  let S : Set X := {a, b, c, e}
  let T := (taxonRestrictionGraph N S).treeOfBlobs.suppressDegreeTwo
  let va := restrictionTaxonVertex N S a (by simp [S])
  let vb := restrictionTaxonVertex N S b (by simp [S])
  let vc := restrictionTaxonVertex N S c (by simp [S])
  let ve := restrictionTaxonVertex N S e (by simp [S])
  (¬ DisplaysQuartet T va vb vc ve ∧ ¬ DisplaysQuartet T va vc vb ve ∧
    ¬ DisplaysQuartet T va ve vb vc) ∨
    DisplaysQuartet T va vb vc ve ∨ DisplaysQuartet T va vc vb ve

/-- For a rooted binary phylogenetic network on at least five taxa, let `a, b, c, d, e`
be distinct. If `{a,b,c,d}` and `{b,c,d,e}` are B-quartets on the original network, and
at least one of `{a,b,c,e}`, `{a,b,d,e}`, `{a,c,d,e}` is a B-quartet or a T-quartet
separating `a` and `e` on its induced four-taxon network, then all three are B-quartets
on the original network. Separation means `ax|ye` or `ay|xe`, excluding `ae|xy`.
The induced condition uses the root-to-selected-leaf path union: suppression and pruning
above its lowest stable ancestor do not change the reduced tree's taxon pairings.

Source: E. S. Allman, H. Baños, J. D. Mitchell and J. A. Rhodes,
"The tree of blobs of a species network: identifiability under the coalescent",
Journal of Mathematical Biology 86 (2023), 10, Theorem 2,
https://doi.org/10.1007/s00285-022-01838-9. -/
public theorem_wanted bQuartet_inference {X V E : Type*} [Finite X] [Finite V] [Finite E]
    (N : RootedBinaryNetwork X V E) (a b c d e : X)
    (h_taxa : 5 ≤ Nat.card X) (h_distinct : [a, b, c, d, e].Nodup)
    (h_abcd : N.IsBQuartet a b c d) (h_bcde : N.IsBQuartet b c d e)
    (h_induced : InducedBOrSeparated N a b c e ∨
      InducedBOrSeparated N a b d e ∨ InducedBOrSeparated N a c d e) :
    N.IsBQuartet a b c e ∧ N.IsBQuartet a b d e ∧ N.IsBQuartet a c d e

end WantedExt.Biology.BQuartetInferenceWanted
