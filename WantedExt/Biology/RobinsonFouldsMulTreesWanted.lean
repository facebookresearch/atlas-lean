/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-! # NP-completeness of Robinson–Foulds distance between mul-trees -/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped symmDiff

/-- Vertex labels and an explicit edge list. Only labels at leaves are used;
the label-list length is the vertex count, so input size bounds the number of vertices. -/
abbrev TreeCode := List ℕ × List (ℕ × ℕ)

/-- The simple graph on the vertices `0, …, n - 1`, where `n` is the length of the vertex-label
list, in which two distinct vertices are adjacent exactly when the edge list contains the pair in
either order. -/
def graph (t : TreeCode) : SimpleGraph (Fin t.1.length) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ t.2

instance (t : TreeCode) : DecidableRel (graph t).Adj :=
  inferInstanceAs (DecidableRel
    (SimpleGraph.fromRel fun u v : Fin t.1.length => (u.val, v.val) ∈ t.2).Adj)

/-- The degree-one vertices of a mul-tree. -/
abbrev Leaf (t : TreeCode) := {v : Fin t.1.length // (graph t).degree v = 1}

/-- The label of a leaf: the entry of the vertex-label list at the leaf's vertex. Repeated labels
are allowed, and the label set is the image of this map, making it surjective onto that set. -/
def leafLabel (t : TreeCode) (l : Leaf t) : ℕ := t.1.get l.val

/-- A finite unrooted tree with a simple edge-list presentation; no binary-degree restriction
is imposed. -/
def WellFormed (t : TreeCode) : Prop :=
  t.2.Nodup ∧
    (∀ e ∈ t.2, e.1 < t.1.length ∧ e.2 < t.1.length ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ t.2) ∧
    (graph t).IsTree

/-- Each original label occurs equally often in both leaf sets. -/
def MatchingMultiplicities (t s : TreeCode) : Prop :=
  ∀ a : ℕ, Fintype.card {l : Leaf t // leafLabel t l = a} =
    Fintype.card {l : Leaf s // leafLabel s l = a}

/-- A label-preserving bijection `e` from the leaves of `t` to the leaves of `s`: every leaf `l` of
`t` has the same label as `e l`. Giving the leaves of `t` their own identities as distinct labels
and labelling the leaves of `s` through `e.symm`, each distinct label refines the same original
label. -/
def Consistent (t s : TreeCode) (e : Leaf t ≃ Leaf s) : Prop :=
  ∀ l : Leaf t, leafLabel t l = leafLabel s (e l)

open Classical in
/-- Both sides of each edge split, for a graph with a specified placement of distinct taxa.
For a tree, the side containing `v` consists of the leaves closer to `v` than to `u`. -/
noncomputable def splitSides {V X : Type} [Fintype V] [Fintype X]
    [DecidableEq X] (G : SimpleGraph V) (label : X → V) : Finset (Finset X) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun e : V × V => G.Adj e.1 e.2).image
    fun e => Finset.univ.filter fun x => G.dist (label x) e.2 < G.dist (label x) e.1

/-- Ordinary RF distance on a common set of distinct taxa, counting each split once. -/
noncomputable def ordinaryRF {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq X] (G : SimpleGraph V) (H : SimpleGraph W)
    (labelG : X → V) (labelH : X → W) : ℕ :=
  (splitSides G labelG ∆ splitSides H labelH).card / 2

/-- On unrooted binary trees this is exactly the prerequisite RF distance, including its
normalization by counting each split once. -/
theorem ordinaryRF_eq_rfDist {X : Type} [Fintype X] [DecidableEq X]
    (a : X) (T S : UnrootedBinaryTree X) :
    ordinaryRF T.G S.G (fun x => (T.label x).val) (fun x => (S.label x).val) =
      rfDist a T S := by
  classical
  have sides (U : UnrootedBinaryTree X) :
      splitSides U.G (fun x => (U.label x).val) = edgeSplits U := by
    ext C
    simp [splitSides, edgeSplits, edgeSide]
  have h := two_mul_rfDist a T S
  rw [splitSet_eq_edgeSplits, splitSet_eq_edgeSplits] at h
  rw [ordinaryRF, sides, sides, ← h]
  exact Nat.mul_div_cancel_left _ Nat.zero_lt_two

/-- Some label-preserving bijection `e` from the leaves of `t` to the leaves of `s` (see
`Consistent`) gives ordinary RF distance at most `d` between the two underlying graphs, each leaf
`e l` of `s` taking the identity of `l`. The underlying graphs are fixed, and negative integer
thresholds reject. -/
def DistanceAtMost (t s : TreeCode) (d : ℤ) : Prop :=
  ∃ e : Leaf t ≃ Leaf s, Consistent t s e ∧
    (ordinaryRF (graph t) (graph s) (fun l : Leaf t => l.val)
      (fun l : Leaf t => (e l).val) : ℤ) ≤ d

/-- Two mul-trees and a signed binary integer threshold. `true` denotes a negative sign. -/
abbrev Instance := TreeCode × TreeCode × (Bool × ℕ)

/-- Interpret the sign and binary magnitude without converting negative thresholds to naturals. -/
def threshold (i : Instance) : ℤ :=
  if i.2.2.1 then -(i.2.2.2 : ℤ) else (i.2.2.2 : ℤ)

open Classical in
/-- The concrete bitstring language for the generalized RF-distance decision problem.
It uses the existing binary-natural, product, and list encodings and rejects malformed inputs. -/
noncomputable def mulTreeRFDec : Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | none => false
  | some i => decide (WellFormed i.1 ∧ WellFormed i.2.1 ∧
      MatchingMultiplicities i.1 i.2.1 ∧ DistanceAtMost i.1 i.2.1 (threshold i))

/-- Deciding whether the generalized Robinson–Foulds distance between two finite unrooted
mul-trees with matching label multiplicities is at most an integer threshold is NP-complete.
The generalized distance minimizes ordinary RF distance over consistent full differentiations,
which preserve the two underlying trees. Trees need not be binary, and internal vertices of any
degree, including two, are allowed. The source states the result for mul-trees whose internal
vertices all have degree at least three; it does not prove the case with internal vertices of degree
two. Labels are represented by natural numbers, and the explicit vertex-label and edge lists give
unbounded finite inputs.

Source: R. Chaudhary, J. G. Burleigh and D. Fernández-Baca,
"Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds
distance", Algorithms for Molecular Biology 8 (2013), 28, section "Mul-trees and RF distance",
Theorem 1 and Additional file 1, https://doi.org/10.1186/1748-7188-8-28. -/
public theorem_wanted mulTreeRFDec_npComplete :
  Cslib.Complexity.NPComplete mulTreeRFDec

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
