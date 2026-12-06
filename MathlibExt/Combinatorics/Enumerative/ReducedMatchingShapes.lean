/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-!
# Reduced shapes of ordered matchings

Vertices are numbered from zero. Deleting isolated vertices can create parallel
arcs that were not parallel before deletion. Consequently the level-five shape
first closes the gaps in the order and *then* contracts each maximal stack.

Reference: C. M. Reidys and R. R. Wang, J. Comput. Biol. 17 (2010), 1575–1590,
§§2–3, doi:10.1089/cmb.2010.0006.
-/

namespace ReducedMatchingShape

/-- An arc is written with its smaller endpoint first. -/
abbrev Arc := ℕ × ℕ

/-- A diagram records the size of the ambient order, including isolated end vertices. -/
structure Diagram where
  size : ℕ
  arcs : Finset Arc
  deriving DecidableEq

/-- Vertices of positive degree. -/
def endpoints (a : Finset Arc) : Finset ℕ := a.image Prod.fst ∪ a.image Prod.snd

/-- The two endpoint sets of distinct arcs must be disjoint. -/
abbrev IsPartialMatching (a : Finset Arc) : Prop :=
  ∀ p ∈ a, ∀ q ∈ a, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The endpoints alternate, in either order. -/
abbrev Cross (p q : Arc) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

/-- No subset of exactly `k` arcs has all its distinct pairs crossing. -/
abbrev Noncrossing (k : ℕ) (a : Finset Arc) : Prop :=
  ∀ t ∈ a.powersetCard k, ¬ (∀ p ∈ t, ∀ q ∈ t, p ≠ q → Cross p q)

/-- The next parallel arc toward the interior of `p`. -/
def inside (p : Arc) : Arc := (p.1 + 1, p.2 - 1)

/-- Retain the innermost arc of each maximal run of consecutive parallel arcs. -/
def stackEnds (a : Finset Arc) : Finset Arc := a.filter fun p => inside p ∉ a

/-- Every maximal stack has at least `σ` members. Test from its innermost arc
outward; the bound on `j` prevents truncated subtraction from repeating an endpoint. -/
abbrev Canonical (σ : ℕ) (a : Finset Arc) : Prop :=
  ∀ p ∈ stackEnds a, ∀ j ∈ Finset.range σ, j ≤ p.1 ∧ (p.1 - j, p.2 + j) ∈ a

/-- In a reduced diagram every maximal stack is a singleton. -/
abbrev Reduced (a : Finset Arc) : Prop := stackEnds a = a

/-- Number of length-one arcs. These are allowed in a matching or shape. -/
def shortArcs (a : Finset Arc) : ℕ := (a.filter fun p => p.2 = p.1 + 1).card

/-- The new label of a retained vertex: the number of smaller retained vertices. -/
def newLabel (s : Finset ℕ) (i : ℕ) : ℕ := (s.filter (· < i)).card

/-- Order-preserving relabeling of arcs whose endpoints are among `s`. -/
def relabel (s : Finset ℕ) (a : Finset Arc) : Diagram :=
  ⟨s.card, a.image fun p => (newLabel s p.1, newLabel s p.2)⟩

/-- Delete all isolated vertices and close the gaps in the order. -/
def deleteIsolates (d : Diagram) : Diagram := relabel (endpoints d.arcs) d.arcs

/-- Collapse stacks to their innermost arcs, leaving isolated vertices in place
relative to surviving endpoints, and relabel in increasing order. -/
def core (d : Diagram) : Diagram :=
  let a := stackEnds d.arcs
  relabel ((Finset.range d.size \ endpoints d.arcs) ∪ endpoints a) a

/-- Level-five shape: deletion takes place before computing the maximal stacks. -/
def shape (d : Diagram) : Diagram := core (deleteIsolates d)

/-- Oriented arcs on the given finite order with the indicated minimum length. -/
def allowedArcs (n gap : ℕ) : Finset Arc :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => p.1 < p.2 ∧ gap ≤ p.2 - p.1

/-- Finite set of `k`-noncrossing partial matchings with a length bound. -/
def diagrams (k n gap : ℕ) : Finset (Finset Arc) :=
  ((allowedArcs n gap).powerset).filter fun a => IsPartialMatching a ∧ Noncrossing k a

/-- Perfect matchings; a vertex is never left isolated. -/
def matchings (k n : ℕ) : Finset (Finset Arc) :=
  (diagrams k n 1).filter fun a => endpoints a = Finset.range n

/-- Reduced perfect matchings; no length restriction beyond distinct endpoints. -/
def shapes (k n : ℕ) : Finset (Finset Arc) := (matchings k n).filter Reduced

/-- Structures of length `n`: the length bound is two, on the original order,
and the stack-size condition is imposed before deleting any isolated vertex. -/
def structures (k σ n : ℕ) : Finset (Finset Arc) := (diagrams k n 2).filter (Canonical σ)

/-- The finite image of the structures of exactly this length, not a multiset
of their shapes. Multiple representatives of the same shape count only once. -/
def realized (k σ n : ℕ) : Finset Diagram :=
  (structures k σ n).image fun a => shape ⟨n, a⟩

/-- `f_k(2n,0)`: the index `n` counts pairs, not vertices. -/
def matchingCount (k n : ℕ) : ℕ := (matchings k (2 * n)).card

/-- `g_k(n,m)`: unrestricted stack lengths, exactly `m` short arcs. -/
def markedMatchingCount (k n m : ℕ) : ℕ :=
  ((matchings k (2 * n)).filter fun a => shortArcs a = m).card

/-- `i_k(n,m)`: exactly `n` shape arcs, of which `m` are short. -/
def markedShapeCount (k n m : ℕ) : ℕ :=
  ((shapes k (2 * n)).filter fun a => shortArcs a = m).card

/-- Unmarked shapes on `2n` vertices. -/
def shapeCount (k n : ℕ) : ℕ := (shapes k (2 * n)).card

/-- Distinct shapes realized by structures on `n` vertices. -/
def realizedCount (k σ n : ℕ) : ℕ := (realized k σ n).card

theorem newLabel_range {n i : ℕ} (hi : i ≤ n) : newLabel (Finset.range n) i = i := by
  have h : (Finset.range n).filter (· < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hj => ⟨lt_of_lt_of_le hj hi, hj⟩⟩
  simp [newLabel, h]

theorem relabel_range {a : Finset Arc} {n : ℕ} (ha : endpoints a ⊆ Finset.range n) :
    relabel (Finset.range n) a = ⟨n, a⟩ := by
  have h (p : Arc) (hp : p ∈ a) :
      (newLabel (Finset.range n) p.1, newLabel (Finset.range n) p.2) = p := by
    have hl := ha (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    have hr := ha (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))
    exact Prod.ext (newLabel_range (Finset.mem_range.mp hl).le)
      (newLabel_range (Finset.mem_range.mp hr).le)
  simp only [relabel, Finset.card_range, Diagram.mk.injEq, true_and]
  exact (Finset.image_congr h).trans Finset.image_id'

/-- Deleting isolated vertices does not change a perfect matching. -/
theorem deleteIsolates_eq_self {d : Diagram} (h : endpoints d.arcs = Finset.range d.size) :
    deleteIsolates d = d := by
  rw [deleteIsolates, h]
  exact relabel_range h.subset

/-- The normal form is fixed even when it contains short arcs. -/
theorem shape_eq_self {d : Diagram} (h : endpoints d.arcs = Finset.range d.size)
    (hr : Reduced d.arcs) : shape d = d := by
  rw [shape, deleteIsolates_eq_self h]
  simp only [core, hr, h, Finset.sdiff_self, Finset.empty_union]
  exact relabel_range h.subset

/-- Membership in the image means existence at this exact length, rather than
the number of preimages or realizability at some unspecified length. -/
theorem mem_realized {k σ n : ℕ} {d : Diagram} :
    d ∈ realized k σ n ↔ ∃ a ∈ structures k σ n, shape ⟨n, a⟩ = d := Finset.mem_image

end ReducedMatchingShape
