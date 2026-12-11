/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CompactedDeBruijnUnitigs

/-!
# Small oriented DNA assembly graphs

The chain `AC → CG → GT` contracts, the fork `AC → CG, CT` does not, and the cycle
`AC → CA → AC` contracts to one vertex with a loop. A single `AA` has a forced loop but
saves no vertex. Letters use the DNA encoding `A = 0, C = 1, G = 2, T = 3`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.CompactedDeBruijnUnitigs

open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn
open Domains.Biology.ComputationalBiology.CompactedDeBruijnUnitigs

private abbrev ac : List (Fin 4) := [0, 1]
private abbrev cg : List (Fin 4) := [1, 2]
private abbrev gt : List (Fin 4) := [2, 3]
private abbrev ct : List (Fin 4) := [1, 3]
private abbrev ca : List (Fin 4) := [1, 0]
private abbrev aa : List (Fin 4) := [0, 0]
private abbrev chain : Finset (List (Fin 4)) := {ac, cg, gt}
private abbrev fork : Finset (List (Fin 4)) := {ac, cg, ct}
private abbrev cycle : Finset (List (Fin 4)) := {ac, ca}

-- The proper prefix is non-branching but not maximal. Cutting off the first k-mer spells CGT.
example : IsNonBranching chain [ac, cg] ∧ ¬IsUnitig chain [ac, cg] ∧
    IsUnitig chain [ac, cg, gt] ∧ ¬IsCircular chain [ac, cg, gt] ∧
    IsOffsetWalk chain [[ac, cg, gt]] 1 0 ∧ spell (reading [[ac, cg, gt]] 1 0) = [1, 2, 3] := by
  decide

example : (compactedVertices chain).card < chain.card :=
  (dnaUnitigAccounting (k := 2) (by decide) chain (by decide)).2.2.2.2.mpr
    ⟨ac, cg, by decide, by decide⟩

-- A supported DNA read has a unique representation, even when it starts in the middle.
example : ∃! t : List (List (List (Fin 4))) × ℕ × ℕ,
    IsOffsetWalk chain t.1 t.2.1 t.2.2 ∧ spell (reading t.1 t.2.1 t.2.2) = [1, 2, 3] :=
  (unique_compacted_spelling_iff (k := 2) (by decide) chain (by decide) _).mpr (by decide)

-- The two alternative right bases of C prevent either outgoing edge from contracting.
example : deBruijnAdj fork ac cg ∧ deBruijnAdj fork ac ct ∧ outDeg fork ac = 2 ∧
    ¬Forced fork ac cg ∧ compactedVertices fork = {[ac], [cg], [ct]} ∧
    compactedAdj fork [ac] [ct] ∧ ¬compactedAdj fork [ct] [ac] ∧
    IsOffsetWalk fork [[ac], [ct]] 0 0 ∧ spell (reading [[ac], [ct]] 0 0) = [0, 1, 3] := by
  decide

example : ¬((∀ x : Fin 4, x :: [1] ∈ fork ↔ x = 0) ∧
    (∀ y : Fin 4, [1] ++ [y] ∈ fork ↔ y = 2)) :=
  (forced_iff_unique_extensions (k := 2) (by decide) (K := fork) (by decide) [1] 0 2).not.mp
    (by decide)

-- Both cuts are unitigs, but only the least cut represents the circular compacted vertex.
example : IsCircular cycle [ac, ca] ∧ IsUnitig cycle [ca, ac] ∧
    compactedVertices cycle = {[ac, ca]} ∧ compactedAdj cycle [ac, ca] [ac, ca] ∧
    IsOffsetWalk cycle [[ac, ca], [ac, ca]] 1 0 ∧
    spell (reading [[ac, ca], [ac, ca]] 1 0) = [1, 0, 1, 0] := by decide

-- A forced closing edge need not join two distinct k-mers.
example : Forced {aa} aa aa ∧ IsCircular {aa} [aa] ∧
    (compactedVertices {aa}).card = 1 := by decide

-- In the bidirected convention, AC and GT have the same unsigned key but different strand bits.
open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn in
example : (ofLex (signed dnaComplement ac)).1 = (ofLex (signed dnaComplement gt)).1 ∧
    (ofLex (signed dnaComplement ac)).2 ≠ (ofLex (signed dnaComplement gt)).2 :=
  ⟨(same_bidirected_vertex_iff ac gt).mpr (Or.inr (by decide)), by decide⟩

end DomainsTest.Biology.ComputationalBiology.CompactedDeBruijnUnitigs
