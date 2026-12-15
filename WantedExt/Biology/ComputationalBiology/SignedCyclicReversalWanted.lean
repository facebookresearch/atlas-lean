/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.SortingByReversals
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Signed cyclic reversal distance and Euler genus

A signed cyclic permutation determines an embedding scheme of a graph with two vertices
and parallel edges. A face is a component of the boundary formed by joining the sides of
edge bands to the intervening arcs at the vertices. The Euler-genus lower bound concerns
cyclic, not linear, reversals. We state the lower bound, the progress lemma behind the
Hannenhalli–Pevzner algorithm, and equality, with that algorithm, for signed cyclic permutations
with elements of both signs whose interleaving graph has no non-trivial orientable component.

Source: N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed
reversal distance*, GD 2023, LNCS 14465, 95–109,
<https://doi.org/10.1007/978-3-031-49272-3_7>. For the notation, see the authors' version
<https://arxiv.org/abs/2308.10666v3>, §§2.1–2.4 and §4.1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SignedCyclicReversal

open Cslib.Bioinformatics.Rearrangement.SortingByReversals (srevBlock)

/-- A representative of a signed cyclic order on `n` labels. `order` sends positions to labels,
and `negative` specifies the sign of a label, not of a position. Reading starts at position zero;
choosing a different start gives a representative of the same cyclic order. -/
structure SignedOrder (n : ℕ) where
  order : Equiv.Perm (Fin n)
  negative : Fin n → Bool

namespace SignedOrder

variable {n : ℕ}

/-- Signed labels `1, …, n` in the order given by the representative. -/
def word (p : SignedOrder n) : List ℤ :=
  List.ofFn fun i : Fin n =>
    let j := p.order i
    let a : ℤ := (j.val : ℤ) + 1
    if p.negative j then -a else a

/-- The positive identity order: `1, …, n` in that cyclic order, all with positive sign. -/
def identity (n : ℕ) : SignedOrder n := ⟨1, fun _ => false⟩

/-- `q` is a change of the starting position of `p`, or of its flip. A flip reverses the
cyclic order and negates all signs. -/
def IsEquivalent (p q : SignedOrder n) : Prop :=
  ∃ k : ℕ, q.word = p.word.rotate k ∨
    q.word = (p.word.reverse.map fun x => -x).rotate k

/-- A single signed cyclic reversal. Choose a starting position so the nonempty interval
can be written as an ordinary inclusive block, reverse and negate it, then forget the cut.
A rotation is not itself counted as a reversal. -/
def ReversalStep (p q : SignedOrder n) : Prop :=
  ∃ (k i j l : ℕ),
    i ≤ j ∧ j < (p.word.rotate k).length ∧
      q.word = (srevBlock (p.word.rotate k) i j).rotate l

/-- A path of precisely `k` cyclic reversals, beginning at `p` up to rotation and flip and
ending at the positive identity up to rotation and flip. -/
def HasSortingPath (p : SignedOrder n) (k : ℕ) : Prop :=
  ∃ path : Fin (k + 1) → SignedOrder n,
    p.IsEquivalent (path 0) ∧ (identity n).IsEquivalent (path (Fin.last k)) ∧
      ∀ i : Fin k, (path i.castSucc).ReversalStep (path i.succ)

/-- Cyclic reversal distance to the positive identity: the least length of a sorting path,
with value infinity if there is no path. Endpoints may be flipped at no cost. -/
noncomputable def reversalDistance (p : SignedOrder n) : ℕ∞ :=
  sInf {d | ∃ k : ℕ, d = (k : ℕ∞) ∧ p.HasSortingPath k}

/-- An endpoint of one side of an edge band: vertex, edge label, and whether that endpoint
is after the edge in the local cyclic order. -/
abbrev BoundaryEnd (n : ℕ) := Bool × Fin n × Bool

/-- Rotation of the incident edges: the positive identity order at the first vertex
(`false`) and the mirror of the input cyclic order at the second (`true`). -/
def rotation (p : SignedOrder n) (vertex : Bool) : Equiv.Perm (Fin n) :=
  if vertex then (p.order.symm.trans (finRotate n).symm).trans p.order else finRotate n

/-- Follow an edge-band side to its other endpoint. An untwisted band pairs opposite local
sides at its ends; a negative signature reverses that pairing. -/
def acrossBand (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) => (!vertex, edge, if p.negative edge then after else !after)

/-- Follow a boundary arc at a vertex: the side after an edge meets the side before its
successor, and the side before an edge meets the side after its predecessor. -/
def aroundVertex (p : SignedOrder n) : BoundaryEnd n → BoundaryEnd n
  | (vertex, edge, after) =>
      if after then (vertex, p.rotation vertex edge, false)
      else (vertex, (p.rotation vertex).symm edge, true)

/-- The unoriented facial boundaries are equivalence classes of band-side endpoints under
joining across bands and around vertices. Counting classes counts each face once, not once
for each direction of travel. -/
def Face (p : SignedOrder n) : Type :=
  Quot fun a b : BoundaryEnd n => b = p.acrossBand a ∨ b = p.aroundVertex a

/-- Number of faces in the two-vertex signed embedding scheme. -/
noncomputable def faceCount (p : SignedOrder n) : ℕ := Nat.card p.Face

/-- Euler genus of the connected two-vertex embedding scheme when `n > 0`:
`2 - 2 + n - faceCount`, the nonnegative difference of edges and faces. -/
noncomputable def eulerGenus (p : SignedOrder n) : ℕ := n - p.faceCount

/-- **Euler-genus lower bound for signed cyclic reversal distance**. For a signed cyclic
permutation on a nonempty set of labels, the Euler genus of its two-vertex embedding scheme
is at most the minimum number of signed cyclic reversals needed to reach the positive
identity. The initial and final orders may be replaced by their flips.

Source: Fuladi, Hubard and de Mesmay, *Degenerate crossing number and signed reversal
distance*, GD 2023, LNCS 14465, 95–109; authors' version arXiv:2308.10666v3, §4.1,
“The Bafna–Pevzner inequality from Euler’s formula”. -/
theorem_wanted eulerGenus_le_reversalDistance (p : SignedOrder (n + 1)) :
    (p.eulerGenus : ℕ∞) ≤ p.reversalDistance

/-- Labels `j` and `j + 1` form a *reversible pair* when they have opposite signs. Labels are
`Fin n`, with `j` standing for `j + 1`; `finRotate n j` is the next label, read cyclically, so the
last label and the first also form a pair.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.1, p. 16)][fuladi2025degenerate]. -/
def IsReversiblePair (p : SignedOrder n) (j : Fin n) : Prop :=
  p.negative j ≠ p.negative (finRotate n j)

/-- Labels `j` and `j + 1` are *homotopic*: both positive and adjacent in the increasing order
`j, j + 1`, or both negative and adjacent in the decreasing order `-(j + 1), -j`, with positions
read cyclically. For two consecutive labels this is the source's homotopy, lying in a common
trivial block.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§2.2, p. 10)][fuladi2025degenerate]. -/
def IsHomotopicPair (p : SignedOrder n) (j : Fin n) : Prop :=
  (p.negative j = false ∧ p.negative (finRotate n j) = false ∧
      finRotate n (p.order.symm j) = p.order.symm (finRotate n j)) ∨
    (p.negative j = true ∧ p.negative (finRotate n j) = true ∧
      finRotate n (p.order.symm (finRotate n j)) = p.order.symm j)

/-- The *interleaving graph* `L_π`. Its vertices are the corners `(j, j + 1)`, one for each label
`j`. In the doubled cyclic arrangement `π*` of the `2n` symbols `j^l, j^r`, a positive entry `j` at
position `t` puts `j^l` at position `2t` and `j^r` at `2t + 1`, and a negative entry puts them the
other way round. Two distinct corners `(j, j + 1)` and `(k, k + 1)` are adjacent when the
intervals from `j^r` to `(j + 1)^l` and from `k^r` to `(k + 1)^l` interleave in `π*`: exactly one
end of the second lies in the cyclic interval of `π*` from `j^r` to `(j + 1)^l`.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.3, p. 18)][fuladi2025degenerate]. -/
def interleavingGraph (p : SignedOrder n) : SimpleGraph (Fin n) :=
  let pos : Fin n → Bool → ℕ := fun j right =>
    2 * (p.order.symm j).val + if right = p.negative j then 0 else 1
  let onArc : ℕ → ℕ → ℕ → Prop := fun a b x =>
    (x + 2 * n - a) % (2 * n) ≤ (b + 2 * n - a) % (2 * n)
  SimpleGraph.fromRel fun j k =>
    ¬ (onArc (pos j true) (pos (finRotate n j) false) (pos k true) ↔
      onArc (pos j true) (pos (finRotate n j) false) (pos (finRotate n k) false))

/-- The interleaving graph `L_π` has a *non-trivial orientable connected component*: a connected
component with at least two corners, none of which is a reversible pair.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.3, p. 18)][fuladi2025degenerate]. -/
def HasNontrivialOrientableComponent (p : SignedOrder n) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ p.interleavingGraph.Reachable j k ∧
    ∀ m, p.interleavingGraph.Reachable j m → ¬ p.IsReversiblePair m

/-- One step of the Hannenhalli–Pevzner algorithm: `q` comes from `p` by a signed cyclic reversal
that makes the labels of a reversible pair `(j, j + 1)` homotopic, for a pair of maximal *score*.
The score of a reversible pair is the number of reversible pairs after such a reversal, which, the
source notes, does not depend on which of the possible reversals is used.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (§4.2, p. 17)][fuladi2025degenerate]. -/
def IsGreedyStep (p q : SignedOrder n) : Prop :=
  ∃ j, p.IsReversiblePair j ∧ p.ReversalStep q ∧ q.IsHomotopicPair j ∧
    ∀ j' q', p.IsReversiblePair j' → p.ReversalStep q' → q'.IsHomotopicPair j' →
      Nat.card {m // q'.IsReversiblePair m} ≤ Nat.card {m // q.IsReversiblePair m}

/-- **Progress lemma.** If labels `j` and `j + 1` form a reversible pair of a signed cyclic
permutation `p`, and a signed cyclic reversal turns `p` into `q`, in which `j` and `j + 1` are
homotopic, then the Euler genus drops by exactly one: `eg(q) = eg(p) - 1`.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (Lemma 4.1, p. 16)][fuladi2025degenerate]. -/
theorem_wanted eulerGenus_add_one_of_isReversiblePair (p q : SignedOrder n) (j : Fin n)
    (hj : p.IsReversiblePair j) (hpq : p.ReversalStep q) (hq : q.IsHomotopicPair j) :
    q.eulerGenus + 1 = p.eulerGenus

/-- **Equality, and the Hannenhalli–Pevzner algorithm.** Let `p` be a non-orientable signed
cyclic permutation, one with labels of both signs, whose interleaving graph has no non-trivial
orientable connected component. Then the signed cyclic reversal distance of `p` equals its Euler
genus. Moreover, every complete run of the Hannenhalli–Pevzner algorithm from `p`, greedy steps
until no reversible pair is left, takes exactly `eg(p)` steps and ends at the positive identity up
to rotation and flip.

The source's Theorem 4.2 assumes that `p` is non-orientable and reduced, meaning that its
portions tree (§2.2) is a single vertex. The hypothesis here is instead that `L_π` has no
non-trivial orientable component. By the source's Lemmas 4.10 and 4.12, for a non-orientable `p`
this says that `p` has no non-trivial orientable portion, the form in which the source's proof of
its Lemma 4.3 uses reducedness. Homotopic labels, which the source identifies by cleaning, are
allowed here. The source says that the algorithm gives a sorting sequence of length `eg(p)`; the
statement says this of every complete run, whichever pair of maximal score and whichever of its
reversals each step takes. The source does not prove the theorem in this form.

Source: [N. Fuladi, A. Hubard and A. de Mesmay, *Degenerate crossing number and signed reversal
distance* (Theorem 4.2, p. 17; Lemma 4.10, p. 23; Lemma 4.12, p. 24)][fuladi2025degenerate]. -/
theorem_wanted reversalDistance_eq_eulerGenus (p : SignedOrder n)
    (hp : ∃ j k, p.negative j ≠ p.negative k) (hred : ¬ p.HasNontrivialOrientableComponent) :
    p.reversalDistance = p.eulerGenus ∧
      ∀ (k : ℕ) (path : Fin (k + 1) → SignedOrder n), path 0 = p →
        (∀ i : Fin k, (path i.castSucc).IsGreedyStep (path i.succ)) →
        (∀ j, ¬ (path (Fin.last k)).IsReversiblePair j) →
        k = p.eulerGenus ∧ (identity n).IsEquivalent (path (Fin.last k))

end SignedOrder

end WantedExt.Biology.ComputationalBiology.SignedCyclicReversal
