/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace WantedExt.GroupTheory.UndirectedSchreierCosetMultigraphWanted

abbrev RightCosets (G : Type*) [Group G] (H : Subgroup G) : Type _ :=
  Quotient (QuotientGroup.rightRel H)

/-- **The undirected Schreier coset multigraph.** Let `G` be a finite group, `H ≤ G` a subgroup,
and `S` a nonempty finite multiset of elements of `G` with `S.map Inv.inv = S`, i.e. each `s`
and `s⁻¹` occur with the same multiplicity. The undirected Schreier coset multigraph
`Sch(G, H, S)` is the `|S|`-regular undirected multigraph with vertex set the right cosets
`H \ G`, in which the edges incident to a vertex `Hg` are indexed by `s ∈ S`, the edge labelled
`s` joining `Hg` to `Hgs` (formally, the neighbor multiset of `Hg` is `S.map (fun s => Hgs)`),
retaining self-loops and parallel edges. Sources: S. Hoory, N. Linial and A. Wigderson,
*Expander graphs and their applications*, Bull. Amer. Math. Soc. 43(4) (2006), 439–561,
Section 11.1, DOI: 10.1090/s0273-0979-06-01126-8; A. Lubotzky, *Discrete Groups, Expanding
Graphs and Invariant Measures*, Birkhäuser (1994), Chapter 1, DOI: 10.1007/978-3-0346-0332-4. -/
public def_wanted undirectedSchreierCosetMultigraph
    (G : Type*) [Group G] [Finite G] (H : Subgroup G)
    (S : Multiset G) (hne : S ≠ 0) (hsymm : S.map Inv.inv = S) :
    { nbrs : RightCosets G H → Multiset (RightCosets G H) //
      ∀ g : G, nbrs ⟦g⟧ = S.map (fun s => ⟦g * s⟧) }

end WantedExt.GroupTheory.UndirectedSchreierCosetMultigraphWanted
