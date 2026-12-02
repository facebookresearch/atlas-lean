/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false

namespace Cslib.WLIdentificationEXPTIMEWanted

/-- **Finite simple uncolored graphs.** A vertex count `order`, with vertices
`Fin order`, and a Boolean adjacency matrix that is symmetric and loop-free. -/
structure Graph where
  order : ℕ
  edge : Fin order → Fin order → Bool
  symmetric : ∀ u v, edge u v = edge v u
  loopless : ∀ u, edge u u = false

/-- **Graph isomorphism.** Two graphs are isomorphic when a vertex bijection
carries one adjacency matrix to the other. -/
def Isomorphic (G H : Graph) : Prop :=
  ∃ e : Fin G.order ≃ Fin H.order, ∀ u v, G.edge u v = H.edge (e u) (e v)

/-- **One-dimensional colors.** Colors retain their full history, and hence are
shared between graphs: every round pairs the old color with the multiset of
neighbour colors. -/
def NeighborColor : ℕ → Type
  | 0 => Unit
  | s + 1 => NeighborColor s × Multiset (NeighborColor s)

/-- **One-dimensional coloring.** Vertex colors start uniform and update by the
old color and the multiset of neighbour colors. -/
def neighborColor (G : Graph) : (s : ℕ) → Fin G.order → NeighborColor s
  | 0, _ => ()
  | s + 1, v => (neighborColor G s v,
      (Finset.univ.filter (fun w => G.edge v w = true)).val.map (neighborColor G s))

/-- **One-dimensional histogram.** The multiset of all vertex colors at round
`s`. -/
def neighborHistogram (G : Graph) (s : ℕ) : Multiset (NeighborColor s) :=
  Finset.univ.val.map (neighborColor G s)

/-- **Higher-dimensional tuple colors.** Round zero records tuple equalities and
adjacencies; each later round keeps the old color and takes the multiset of
joint replacement vectors, one vector per replacement vertex. -/
def TupleColor (k : ℕ) : ℕ → Type
  | 0 => (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)
  | s + 1 => TupleColor k s × Multiset (Fin k → TupleColor k s)

/-- **Higher-dimensional tuple coloring.** Initialization is by tuple equalities
and adjacencies; the update is joint, a single multiset of whole replacement
vectors rather than independent marginals, keeping each round's old color. -/
def tupleColor (G : Graph) (k : ℕ) : (s : ℕ) → (Fin k → Fin G.order) → TupleColor k s
  | 0, v => (fun i j => decide (v i = v j), fun i j => G.edge (v i) (v j))
  | s + 1, v => (tupleColor G k s v,
      Finset.univ.val.map (fun z => fun i => tupleColor G k s (Function.update v i z)))

/-- **Higher-dimensional histogram.** The multiset of all tuple colors at round
`s`. -/
def tupleHistogram (G : Graph) (k s : ℕ) : Multiset (TupleColor k s) :=
  Finset.univ.val.map (tupleColor G k s)

/-- **Weisfeiler–Leman equivalence.** At dimension one, all-round equality of
the vertex histograms; above one, all-round equality of the tuple histograms. -/
def Equivalent (k : ℕ) (G H : Graph) : Prop :=
  if k = 1 then ∀ s, neighborHistogram G s = neighborHistogram H s
  else ∀ s, tupleHistogram G k s = tupleHistogram H k s

/-- **Identification.** Dimension `k` identifies `G` when every finite simple
graph with the same all-round histograms is isomorphic to `G`. Comparison
graphs are unrestricted in order. -/
def Identifies (k : ℕ) (G : Graph) : Prop :=
  ∀ H : Graph, Equivalent k G H → Isomorphic G H

/-- **Weisfeiler–Leman identification dimension.** The natural infimum of the
positive identifying dimensions of `G`. -/
noncomputable def WLdim (G : Graph) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Identifies k G}

/-- **Words.** -/
abbrev Word := List Bool

/-- **Binary languages.** -/
abbrev BinaryLanguage := Set Word

/-- **Binary value.** The value of a bit word read most-significant bit first. -/
def binaryValue (bits : Word) : ℕ :=
  bits.foldl (fun z b => 2 * z + if b then 1 else 0) 0

/-- **Adjacency word.** The full row-major adjacency bits of `G`. -/
def matrixWord (G : Graph) : Word :=
  (List.ofFn (fun i : Fin G.order => List.ofFn (G.edge i))).flatten

/-- **Input encoding.** A unary order header terminated by zero, followed by the
full row-major adjacency bits and then the binary dimension. -/
def inputWord (G : Graph) (bits : Word) : Word :=
  List.replicate G.order true ++ [false] ++ matrixWord G ++ bits

/-- **The identification-dimension language.** Valid encodings of a nonempty
graph with a positive binary dimension, most-significant bit first with initial
bit one, whose identification dimension is at most the encoded dimension. A
malformed word is rejected. -/
def dimensionLanguage : BinaryLanguage :=
  {w | ∃ (G : Graph) (bits : Word),
    0 < G.order ∧ (∃ tail, bits = true :: tail) ∧ 0 < binaryValue bits ∧
    w = inputWord G bits ∧ WLdim G ≤ binaryValue bits}

/-- **Head moves.** -/
inductive Move where
  | left | stay | right
  deriving DecidableEq

/-- **Head displacement.** -/
def Move.displacement : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- **Deterministic local one-tape machines.** A fixed finite alphabet and
finitely many states; the transition reads the state and the scanned symbol,
writes one symbol, moves left, stays or moves right, and enters the next state.
State `0` is initial, `1` accepts and `2` rejects. -/
structure Machine where
  extraSymbols : ℕ
  extraStates : ℕ
  transition : Fin (extraStates + 3) → Fin (extraSymbols + 3) →
    Fin (extraStates + 3) × Fin (extraSymbols + 3) × Move

/-- **Configurations.** A state, a head position on the two-sided tape, and the
tape contents. -/
structure Configuration (M : Machine) where
  state : Fin (M.extraStates + 3)
  head : ℤ
  tape : ℤ → Fin (M.extraSymbols + 3)

/-- **Input symbols.** False, true and blank are `1`, `2` and `0`. -/
def inputSymbol (M : Machine) (b : Bool) : Fin (M.extraSymbols + 3) :=
  if b then 2 else 1

/-- **Initial configurations.** The input sits at the origin onward, the tape is
blank elsewhere, and the head starts at the origin. -/
def initial (M : Machine) (w : Word) : Configuration M where
  state := 0
  head := 0
  tape z := if 0 ≤ z then (w[z.toNat]?).elim 0 (inputSymbol M) else 0

/-- **Halted configurations.** States `1` and `2` are the distinct accepting and
rejecting halts. -/
def Halted {M : Machine} (c : Configuration M) : Prop :=
  c.state = 1 ∨ c.state = 2

/-- **Single steps.** One read/write/head-movement transition; a halted
configuration is frozen, so both halts are absorbing. -/
def step (M : Machine) (c : Configuration M) : Configuration M :=
  if c.state = 1 ∨ c.state = 2 then c else
    let t := M.transition c.state (c.tape c.head)
    { state := t.1, head := c.head + t.2.2.displacement,
      tape := Function.update c.tape c.head t.2.1 }

/-- **Bounded runs.** The configuration after `t` steps from the initial
configuration on `w`. -/
def run (M : Machine) (w : Word) (t : ℕ) : Configuration M :=
  (step M)^[t] (initial M w)

/-- **Machine output.** The binary word beginning at the origin and ending at
its first blank. -/
def Output {M : Machine} (c : Configuration M) (w : Word) : Prop :=
  (∀ i : Fin w.length, c.tape (i.val : ℤ) = inputSymbol M w[i]) ∧
    c.tape (w.length : ℤ) = 0

/-- **Deciding within a bound.** The machine halts on every word within the
bound and is in the accepting state exactly on members. -/
def DecidesWithin (M : Machine) (L : BinaryLanguage) (bound : ℕ → ℕ) : Prop :=
  ∀ w, ∃ t ≤ bound w.length, Halted (run M w t) ∧ ((run M w t).state = 1 ↔ w ∈ L)

/-- **Exponential-time membership.** The language is decided within
`2 ^ (C * (n + 1) ^ d)` for some natural `C` and `d`. -/
def InEXPTIME (L : BinaryLanguage) : Prop :=
  ∃ (M : Machine) (C d : ℕ),
    DecidesWithin M L (fun n => 2 ^ (C * (n + 1) ^ d))

/-- **Computing within a bound.** On every input the machine reaches the
accepting state within the bound with the result word starting at the origin
and a blank immediately after it; cells farther away are unconstrained. -/
def ComputesWithin (M : Machine) (f : Word → Word) (bound : ℕ → ℕ) : Prop :=
  ∀ w, ∃ t ≤ bound w.length, (run M w t).state = 1 ∧ Output (run M w t) (f w)

/-- **Polynomial-time many-one reductions.** A word function computed within
`C * (n + 1) ^ d` for some natural `C` and `d` that preserves membership in
both directions. -/
def PolytimeManyOne (L S : BinaryLanguage) : Prop :=
  ∃ (f : Word → Word) (M : Machine) (C d : ℕ),
    ComputesWithin M f (fun n => C * (n + 1) ^ d) ∧ ∀ w, w ∈ L ↔ f w ∈ S

/-- **EXPTIME-completeness.** Membership in EXPTIME plus hardness for every
EXPTIME language under polynomial-time many-one reductions. -/
def EXPTIMEComplete (S : BinaryLanguage) : Prop :=
  InEXPTIME S ∧ ∀ L : BinaryLanguage, InEXPTIME L → PolytimeManyOne L S

/--
**EXPTIME-completeness of Weisfeiler–Leman identification dimension.** The
language of valid encodings of a nonempty finite simple uncolored graph with a
positive binary dimension `k` whose Weisfeiler–Leman identification dimension
is at most `k` is EXPTIME-complete: it is decided by a deterministic local
one-tape machine in time `2 ^ (C * (n + 1) ^ d)`, and every EXPTIME language
polynomial-time many-one reduces to it.

A positive dimension identifies a graph when every finite simple graph with
the same all-round Weisfeiler–Leman histograms is isomorphic to it; comparison
graphs are unrestricted in order. Dimension one refines uniform vertex colors
by the old color and the multiset of neighbour colors, while higher dimensions
initialize tuples by their equalities and adjacencies and refine them by joint
replacement vectors, keeping each round's old color. Inputs encode the order
in unary terminated by zero, then the full row-major adjacency bits, then the
dimension in binary most-significant bit first with initial bit one.

Source: `OAI.WLIdentification.main` in `ComparatorChallenges/WLIdentification.lean`
of openai/math, and the formalization scope in `lean/docs/133.md` there,
covering "The complexity of identifying a graph by Weisfeiler–Leman
refinement".
-/
public theorem_wanted wl_identification_exptime_complete : EXPTIMEComplete dimensionLanguage

end Cslib.WLIdentificationEXPTIMEWanted
