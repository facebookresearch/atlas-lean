/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits

/-! # Exact recovery by the strict consensus merger -/

@[expose] public section

namespace WantedExt.Biology.ShortQuartetSCMWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

/-- A closest leaf in the branch reached by traversing `u v`. Distances are sums of the
weights on paths in this very tree; all minimizers, including ties, are allowed. -/
def IsNearestLeaf {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ) (u v : T.V) (a : α) : Prop :=
  a ∈ edgeSide T u v ∧
    ∃ p : T.G.Walk u (T.label a), p.IsPath ∧
      ∀ b ∈ edgeSide T u v, ∀ q : T.G.Walk u (T.label b), q.IsPath →
        (p.edges.map w).sum ≤ (q.edges.map w).sum

/-- Four nearest leaves in the four branches incident to an internal edge. -/
def IsShortQuartet {α : Type} [Fintype α] [DecidableEq α]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ) (a : Fin 4 → α) : Prop :=
  ∃ u v r₀ r₁ r₂ r₃ : T.V,
    T.G.Adj u v ∧ T.G.degree u = 3 ∧ T.G.degree v = 3 ∧
    T.G.Adj u r₀ ∧ T.G.Adj u r₁ ∧ r₀ ≠ v ∧ r₁ ≠ v ∧ r₀ ≠ r₁ ∧
    T.G.Adj v r₂ ∧ T.G.Adj v r₃ ∧ r₂ ≠ u ∧ r₃ ≠ u ∧ r₂ ≠ r₃ ∧
    IsNearestLeaf T w u r₀ (a 0) ∧ IsNearestLeaf T w u r₁ (a 1) ∧
    IsNearestLeaf T w v r₂ (a 2) ∧ IsNearestLeaf T w v r₃ (a 3)

/-- Restriction of a split system to `S`: intersect each side with `S`, discard empty
and full sides, and identify duplicates. Identifying duplicate splits suppresses the
vertices of degree two in the minimal subtree spanning `S`. -/
def restrictSplits {α : Type} [DecidableEq α]
    (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.image (· ∩ S)).filter fun C => C.Nonempty ∧ C ≠ S

/-- Add complements relative to `S`, discarding empty and full sides. -/
def completeSides {α : Type} [DecidableEq α]
    (S : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F ∪ F.image (S \ ·)).filter fun C => C.Nonempty ∧ C ≠ S

/-- Split coordinates for a possibly unresolved intermediate tree. A complete compatible
split system specifies its topology without requiring all internal degrees to be three. -/
structure SplitTopology (α : Type) where
  taxa : Finset α
  sides : Finset (Finset α)

/-- Splits of a source tree, with its subtype labels included in the ambient taxon set. -/
noncomputable def sourceTopology {α : Type} [DecidableEq α] (S : Finset α)
    (t : UnrootedBinaryTree {a // a ∈ S}) : SplitTopology α :=
  ⟨S, (edgeSplits t).image fun C => C.image Subtype.val⟩

/-- The edges along the path that becomes the backbone edge with oriented side `D`. -/
def edgeFiber {α : Type} [DecidableEq α]
    (B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  F.filter fun C => C ∩ B = D

/-- The smallest side along an oriented backbone edge. -/
def lowerSide {α : Type} [DecidableEq α]
    (S B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset α :=
  S.filter fun x => ∀ C ∈ edgeFiber B F D, x ∈ C

/-- The largest side along an oriented backbone edge. The difference between
this side and `lowerSide` is precisely the taxa grafted along that edge. -/
def upperSide {α : Type} [DecidableEq α]
    (B : Finset α) (F : Finset (Finset α)) (D : Finset α) : Finset α :=
  (edgeFiber B F D).biUnion id

/-- Reattach grafts along one backbone edge. If both inputs have grafts, retain only the
endpoint splits: one subdivision vertex receives every graft, without resolving their order.
Otherwise preserve the subdivided path from the contributing source. -/
def mergeEdge {α : Type} [DecidableEq α]
    (L R : SplitTopology α) (B D : Finset α) : Finset (Finset α) :=
  let l₀ := lowerSide L.taxa B L.sides D
  let l₁ := upperSide B L.sides D
  let r₀ := lowerSide R.taxa B R.sides D
  let r₁ := upperSide B R.sides D
  if l₀ ≠ l₁ ∧ r₀ ≠ r₁ then
    {l₀ ∪ r₀, l₁ ∪ r₁}
  else
    ((edgeFiber B L.sides D).image (· ∪ r₀)) ∪
      ((edgeFiber B R.sides D).image (l₀ ∪ ·))

/-- Strict consensus merger in split coordinates: take the strict common backbone,
retain the hanging subtrees, and reattach them by `mergeEdge`. Pendant splits are included.
No binary refinement is chosen at a collision. -/
def scm {α : Type} [DecidableEq α] (L R : SplitTopology α) : SplitTopology α :=
  let S := L.taxa ∪ R.taxa
  let B := L.taxa ∩ R.taxa
  let backbone := restrictSplits B L.sides ∩ restrictSplits B R.sides
  let hanging := (L.sides ∪ R.sides).filter fun C => Disjoint C B
  ⟨S, completeSides S
    (S.image (fun a => {a}) ∪ hanging ∪ backbone.biUnion (mergeEdge L R B))⟩

/-- A binary plan specifies both the order of the sources and the parenthesization. -/
inductive MergePlan (ι : Type) where
  | source : ι → MergePlan ι
  | merge : MergePlan ι → MergePlan ι → MergePlan ι

/-- The multiset records every occurrence of a source in a merging plan. -/
def MergePlan.sources {ι : Type} : MergePlan ι → Multiset ι
  | .source i => {i}
  | .merge p q => p.sources + q.sources

/-- Execute a merging plan using the specified strict consensus merger. -/
noncomputable def MergePlan.run {α ι : Type} [DecidableEq α]
    (t : ι → SplitTopology α) : MergePlan ι → SplitTopology α
  | .source i => t i
  | .merge p q => scm (p.run t) (q.run t)

/-- Short-quartet coverage guarantees exact strict consensus merger recovery. The sources
are correct restrictions of a positively weighted unrooted binary target tree, and their
private taxon sets are pairwise disjoint around a common core. Every permissible choice of
nearest leaves is covered. For every binary merging plan using each source exactly once,
the resulting split system is that of a binary tree label-preservingly isomorphic to the
target, equivalently at Robinson–Foulds distance zero from it.

Sources: S. Nelesen, K. Liu, L.-S. Wang, C. R. Linder and T. Warnow,
"DACTAL: divide-and-conquer trees (almost) without alignments", Bioinformatics 28 (2012),
i274–i282, Section 2.1, Theorem 1, and Section 2.2,
https://doi.org/10.1093/bioinformatics/bts218;
P. L. Erdős, M. A. Steel, L. A. Székely and T. J. Warnow,
"A few logs suffice to build (almost) all trees (I)", Random Structures & Algorithms 14
(1999), 153–184. -/
theorem_wanted scm_exact_of_shortQuartet_coverage
    (α ι : Type) [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (T : UnrootedBinaryTree α) (w : Sym2 T.V → ℝ)
    (hWeights : ∀ e ∈ T.G.edgeSet, 0 < w e)
    (S A : ι → Finset α) (X : Finset α)
    (t : (i : ι) → UnrootedBinaryTree {a // a ∈ S i})
    (hTaxa : Finset.univ.biUnion S = Finset.univ)
    (hCore : ∀ i, S i = A i ∪ X)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hCorrect : ∀ i, (sourceTopology (S i) (t i)).sides = restrictSplits (S i) (edgeSplits T))
    (hCoverage : ∀ a : Fin 4 → α, IsShortQuartet T w a → ∃ i, ∀ j, a j ∈ S i) :
    ∀ p : MergePlan ι, p.sources = Finset.univ.val →
      ∃ R : UnrootedBinaryTree α,
        (p.run (fun i => sourceTopology (S i) (t i))).sides = edgeSplits R ∧
        R.Iso T ∧ ∀ a, rfDist a R T = 0

end WantedExt.Biology.ShortQuartetSCMWanted
