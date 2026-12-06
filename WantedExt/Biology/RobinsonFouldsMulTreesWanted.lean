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

/-- The unrooted graph on the explicitly listed vertices. -/
def graph (t : TreeCode) : SimpleGraph (Fin t.1.length) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ t.2

instance (t : TreeCode) : DecidableRel (graph t).Adj :=
  inferInstanceAs (DecidableRel
    (SimpleGraph.fromRel fun u v : Fin t.1.length => (u.val, v.val) ∈ t.2).Adj)

/-- The degree-one vertices of a mul-tree. -/
abbrev Leaf (t : TreeCode) := {v : Fin t.1.length // (graph t).degree v = 1}

/-- Repeated labels are allowed. The label set is the image of this map, making it surjective
onto that set. -/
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

/-- Give the leaves of `t` their own identities as distinct labels, and label the leaves of
`s` using `e.symm`. Consistency means each distinct label refines the same original label.
Every pair of consistent full differentiations has this form after a common relabeling. -/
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
  omega

/-- The minimum over consistent full differentiations is at most `d` exactly when one such
differentiation has distance at most `d`: the choices form a finite nonempty set when label
multiplicities match. The underlying graphs are fixed, and negative integer thresholds reject. -/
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
which preserve the two underlying trees. Trees need not be binary. Labels are represented by
natural numbers, and the explicit vertex-label and edge lists give unbounded finite inputs.

Source: R. Chaudhary, J. G. Burleigh and D. Fernández-Baca,
"Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds
distance", Algorithms for Molecular Biology 8 (2013), 28, section "Mul-trees and RF distance",
Theorem 1 and Additional file 1, https://doi.org/10.1186/1748-7188-8-28. -/
public theorem_wanted mulTreeRFDec_npComplete :
  Cslib.Complexity.NPComplete mulTreeRFDec

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
