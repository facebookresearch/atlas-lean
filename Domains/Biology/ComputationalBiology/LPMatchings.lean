/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# L & P matchings and inflated hairpins

A complete matching of an ordered backbone is represented by arcs with the left endpoint first.
Vertices are numbered from `0` to `2 * n - 1`, rather than from `1` to `2 * n`. The L & P family
starts from a single edge or a hairpin, inflates edges into ladders, and inserts whole noncrossing
matchings into gaps. The rearrangement of an inflated hairpin permutes the owners of its right
endpoints, keeping all endpoint positions fixed.

## Reference

* M. A. Martinez and M. Riehl, *A bijection between the set of nesting-similarity classes and
  L & P matchings*, Discrete Mathematics & Theoretical Computer Science 19(2) (2018),
  [doi:10.23638/dmtcs-19-2-1](https://doi.org/10.23638/dmtcs-19-2-1), definitions and §1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.LPMatchings

open Finset
open Cslib.Bioinformatics.RNA.Nussinov (IsStructure)

/-- A pair of endpoint positions, with the left endpoint first for an arc of a matching.
Source: Martinez and Riehl (2018), introduction. -/
abbrev Arc := ℕ × ℕ

/-- A complete matching on `2 * n` positions has increasing, in-bounds arcs, disjoint endpoints,
and covers every position `0, …, 2 * n - 1`. Source: Martinez and Riehl (2018), introduction. -/
def IsComplete (n : ℕ) (M : Finset Arc) : Prop :=
  (∀ p ∈ M, p.1 < p.2 ∧ p.2 < 2 * n) ∧
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  (∀ v ∈ range (2 * n), ∃ p ∈ M, v = p.1 ∨ v = p.2)

/-- Arc `p` nests arc `q` if their endpoints are in the order `p₁ < q₁ < q₂ < p₂`.
Source: Martinez and Riehl (2018), introduction. -/
def Nests (p q : Arc) : Prop := p.1 < q.1 ∧ q.1 < q.2 ∧ q.2 < p.2

/-- Arc `p` crosses arc `q` from the left if the endpoints satisfy `p₁ < q₁ < p₂ < q₂`.
Source: Martinez and Riehl (2018), introduction. -/
def Crosses (p q : Arc) : Prop := p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2

/-- In a hairpin the left endpoints are adjacent and the right endpoints are adjacent in the
same order. Source: Martinez and Riehl (2018), Figure 1(a). -/
def FormsHairpin (p q : Arc) : Prop := q.1 = p.1 + 1 ∧ q.2 = p.2 + 1

/-- An arc set is a ladder if each distinct pair of arcs is nested in one direction.
Source: Martinez and Riehl (2018), Figure 1(b). -/
def IsLadder (A : Finset Arc) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Nests p q ∨ Nests q p

/-- Number of nested pairs; the arc with the smaller left endpoint is counted first.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def nestingCount (M : Finset Arc) : ℕ := by
  classical
  exact ((M.product M).filter fun p => Nests p.1 p.2).card

/-- Number of crossed pairs; the arc with the smaller left endpoint is counted first.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def crossingCount (M : Finset Arc) : ℕ := by
  classical
  exact ((M.product M).filter fun p => Crosses p.1 p.2).card

/-- The noncrossing condition on the matching diagram uses the existing RNA structure predicate
with every pair of letters allowed and minimum interior length zero. The separate `IsComplete`
predicate imposes that every vertex is matched. Source: Martinez and Riehl (2018), introduction. -/
def IsNoncrossing (n : ℕ) (M : Finset Arc) : Prop :=
  IsStructure (fun _ _ : Unit => True) 0 (List.replicate (2 * n) ()) M

/-- A complete matching is noncrossing exactly when its crossing count is zero, as in Martinez
and Riehl (2018), introduction. The equivalence with the Nussinov representation is derived here. -/
theorem isNoncrossing_iff_crossingCount_eq_zero {n : ℕ} {M : Finset Arc}
    (hM : IsComplete n M) : IsNoncrossing n M ↔ crossingCount M = 0 := by
  classical
  have hzero : crossingCount M = 0 ↔ ∀ p ∈ M, ∀ q ∈ M, ¬ Crosses p q := by
    rw [crossingCount, card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h p hp q hq
      exact h (mk_mem_product hp hq)
    · rintro h ⟨p, q⟩ hpq
      exact h p (mem_product.mp hpq).1 q (mem_product.mp hpq).2
  rw [hzero]
  constructor
  · exact fun h => h.noncrossing
  · intro h
    refine ⟨fun p hp => by simpa using (hM.1 p hp).1, ?_, hM.2.1, h⟩
    intro p hp
    have hr := (hM.1 p hp).2
    have hl := (hM.1 p hp).1.trans hr
    exact ⟨(), (), by simp [hl], by simp [hr], trivial⟩

/-- Replace arc `e` by a ladder of `extra + 1` arcs. Its left and right endpoint blocks replace
the old endpoints, retaining the order of all other positions. The right block is paired in reverse
order with the left block. Source: Martinez and Riehl (2018), introduction and Figure 1(b). -/
def inflateEdge (M : Finset Arc) (e : Arc) (extra : ℕ) : Finset Arc :=
  let shift := fun x : ℕ => x + (if e.1 < x then extra else 0) + (if e.2 < x then extra else 0)
  ((M.erase e).image fun p => (shift p.1, shift p.2)) ∪
    ((range (extra + 1)).image fun j => (e.1 + j, e.2 + 2 * extra - j))

/-- Insert a matching `N` on `2 * m` positions in one backbone gap of `M`. Position `cut` is the
first inserted position; `cut = 0` and `cut = 2 * n` give the two outside gaps of an `n`-edge
matching. Source: Martinez and Riehl (2018), §1, Figure 3. -/
def insertMatching (M N : Finset Arc) (cut m : ℕ) : Finset Arc :=
  let shift := fun x : ℕ => if x < cut then x else x + 2 * m
  (M.image fun p => (shift p.1, shift p.2)) ∪ (N.image fun p => (cut + p.1, cut + p.2))

/-- The L & P grammar starts with a single edge or a two-edge hairpin. One may inflate an edge
into a ladder or insert a complete noncrossing matching into one gap. Source: Martinez and Riehl
(2018), introduction and §1. -/
inductive GeneratesLP : ℕ → Finset Arc → Prop
  | single : GeneratesLP 1 {(0, 1)}
  | hairpin : GeneratesLP 2 {(0, 2), (1, 3)}
  | inflate {n : ℕ} {M : Finset Arc} (h : GeneratesLP n M) {e : Arc} (he : e ∈ M)
      (extra : ℕ) : GeneratesLP (n + extra) (inflateEdge M e extra)
  | insert {n m cut : ℕ} {M N : Finset Arc} (h : GeneratesLP n M) (hc : cut ≤ 2 * n)
      (hN : IsComplete m N) (hnc : IsNoncrossing m N) :
      GeneratesLP (n + m) (insertMatching M N cut m)

/-- L & P matchings are the complete matchings given by the L & P grammar.
Source: Martinez and Riehl (2018), introduction and §1. -/
def IsLP (n : ℕ) (M : Finset Arc) : Prop := IsComplete n M ∧ GeneratesLP n M

/-- The two nonempty arc sets of a maximal inflated hairpin are ladders; every arc of `A` crosses
every arc of `B` from the left, and every crossing of the matching runs from `A` to `B`.
Source: Martinez and Riehl (2018), Definition 1. -/
def IsInflatedHairpin (M A B : Finset Arc) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ A ⊆ M ∧ B ⊆ M ∧ IsLadder A ∧ IsLadder B ∧
    (∀ p ∈ A, ∀ q ∈ B, Crosses p q) ∧
    ∀ p ∈ M, ∀ q ∈ M, Crosses p q → p ∈ A ∧ q ∈ B

/-- Every arc outside the hairpin lies in one gap of its endpoints, including the two outside
intervals: it has no hairpin endpoint strictly between its two endpoints.
Source: Martinez and Riehl (2018), §1, Figure 3. -/
def InHairpinGaps (M A B : Finset Arc) : Prop :=
  ∀ p ∈ M, p ∉ A ∪ B → ∀ e ∈ A ∪ B, ¬ (p.1 < e.1 ∧ e.1 < p.2) ∧ ¬ (p.1 < e.2 ∧ e.2 < p.2)

/-- The positions of the left endpoints in the LR sequence. On a complete matching the complement
is exactly the right endpoints. Source: Martinez and Riehl (2018), introduction. -/
def leftEndpoints (M : Finset Arc) : Finset ℕ := M.image Prod.fst

/-- The noncrossing representative of a complete matching `M` is a complete and noncrossing
matching on the same backbone with the same left endpoint set, i.e. the same LR sequence.
Source: Martinez and Riehl (2018), introduction. -/
def IsNCRepresentative (n : ℕ) (M N : Finset Arc) : Prop :=
  IsComplete n N ∧ IsNoncrossing n N ∧ leftEndpoints N = leftEndpoints M

/-- Read arcs from left to right by right endpoint, identifying each arc by its left endpoint.
On a matching this is the same order of edge labels as in Martinez and Riehl (2018), Lemma 1. -/
def rightEndpointOwners (A : Finset Arc) : List ℕ :=
  ((A.image fun p => toLex (p.2, p.1)).sort).map fun p => (ofLex p).2

/-- Keep all endpoint positions but assign the increasing right endpoints of the hairpin first
to the arcs in `B` in reverse left-endpoint order, then to the arcs in `A` in reverse left-endpoint
order. Arcs outside the hairpin are left unchanged. Source: Martinez and Riehl (2018), Lemma 1. -/
def rearrangeHairpin (M A B : Finset Arc) : Finset Arc :=
  let owners := ((leftEndpoints B).sort).reverse ++ ((leftEndpoints A).sort).reverse
  let rights := ((A ∪ B).image Prod.snd).sort
  (M \ (A ∪ B)) ∪ (owners.zip rights).toFinset

/-- The finite set of all complete matchings on `2 * n` vertices. The enumeration by filtering
the powerset of the set of possible endpoint pairs is derived here. -/
noncomputable def completeMatchings (n : ℕ) : Finset (Finset Arc) := by
  classical
  exact ((range (2 * n)).product (range (2 * n))).powerset.filter (IsComplete n)

/-- A diagram occurs in the finite enumeration precisely when it is a complete matching; derived
here from the bounds on its endpoints. -/
theorem mem_completeMatchings {n : ℕ} {M : Finset Arc} :
    M ∈ completeMatchings n ↔ IsComplete n M := by
  classical
  rw [completeMatchings, mem_filter, mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  intro p hp
  obtain ⟨hlt, hr⟩ := h.1 p hp
  exact mem_product.mpr ⟨mem_range.mpr (hlt.trans hr), mem_range.mpr hr⟩

/-- The number of complete noncrossing matchings on `2 * n` ordered positions.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def noncrossingCount (n : ℕ) : ℕ := by
  classical
  exact ((completeMatchings n).filter (IsNoncrossing n)).card

/-- The number of L & P matchings on `2 * n` ordered positions.
Source: Martinez and Riehl (2018), introduction. -/
noncomputable def lpCount (n : ℕ) : ℕ := by
  classical
  exact ((completeMatchings n).filter (GeneratesLP n)).card

end Domains.Biology.ComputationalBiology.LPMatchings
