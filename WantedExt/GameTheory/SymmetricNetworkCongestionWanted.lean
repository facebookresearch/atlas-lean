/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import MathlibExt.Computability.BinaryNatEncoding

/-! # Polynomial-time pure equilibria in symmetric network congestion games -/

@[expose] public section

namespace MathlibExt.GameTheory.SymmetricNetworkCongestion

open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.GameTheory.PotentialGame

/-- A finite network input: inclusive vertex bound, source, sink, unary player list,
and a list of arcs with tail, head and rational delay tables. Each table entry is a
natural numerator and a positive denominator. Arc indices distinguish parallel arcs.
The existing binary natural, product and list encodings encode this tuple. -/
abbrev Input := ℕ × ℕ × ℕ × List Bool × List (ℕ × ℕ × List (ℕ × ℕ))

namespace Input

/-- The number of players, represented explicitly rather than in binary. -/
def playerCount (I : Input) : ℕ := I.2.2.2.1.length

/-- The finite vertex set, including every label up to the inclusive bound. -/
abbrev Vertex (I : Input) := Fin (I.1 + 1)

/-- Arc identities are indices in the input arc list. -/
abbrev Edge (I : Input) := Fin I.2.2.2.2.length

/-- The common source; well-formed inputs ensure that reduction modulo the bound
does not change the supplied label. -/
def source (I : Input) : I.Vertex := Fin.ofNat (I.1 + 1) I.2.1

/-- The common sink: the input's sink label, reduced modulo bound + 1 to a vertex (unchanged
on well-formed inputs). -/
def sink (I : Input) : I.Vertex := Fin.ofNat (I.1 + 1) I.2.2.1

/-- The tail of arc `e`: the first entry of the `e`-th input arc, reduced modulo bound + 1. -/
def tail (I : Input) (e : I.Edge) : I.Vertex :=
  Fin.ofNat (I.1 + 1) (I.2.2.2.2.get e).1

/-- The head of arc `e`: the second entry of the `e`-th input arc, reduced modulo bound + 1. -/
def head (I : Input) (e : I.Edge) : I.Vertex :=
  Fin.ofNat (I.1 + 1) (I.2.2.2.2.get e).2.1

/-- The delay at load `j`, using table index `j - 1`. Loads outside `1, …, k`
are clamped to the first or last entry; these values do not affect player costs. -/
def delay (I : Input) (e : I.Edge) (j : ℕ) : ℚ :=
  let c := (I.2.2.2.2.get e).2.2.getD
    (min (j - 1) (I.playerCount - 1)) (0, 1)
  (c.1 : ℚ) / c.2

/-- Valid labels, distinct terminals, and a nondecreasing table of `k` nonnegative
rational delays on every arc. -/
def WellFormed (I : Input) : Prop :=
  I.2.1 ≤ I.1 ∧ I.2.2.1 ≤ I.1 ∧ I.2.1 ≠ I.2.2.1 ∧
    ∀ e : I.Edge,
      (I.2.2.2.2.get e).1 ≤ I.1 ∧ (I.2.2.2.2.get e).2.1 ≤ I.1 ∧
      (I.2.2.2.2.get e).2.2.length = I.playerCount ∧
      (∀ c ∈ (I.2.2.2.2.get e).2.2, 0 < c.2) ∧ Monotone (I.delay e)

/-- The common strategy set: all directed simple source-to-sink paths. Distinct
arrival vertices, also distinct from the source, exclude repeated arcs and cycles. -/
abbrev Path (I : Input) :=
  {l : List I.Edge // IsArcWalk I.tail I.head I.source I.sink l ∧
    (I.source :: l.map I.head).Nodup}

/-- The symmetric network game, reusing the congestion-game costs and potential.
Simple paths use each original arc at most once. -/
noncomputable def game (I : Input) :
    CongestionGame (Fin I.playerCount) I.Edge (fun _ => I.Path) where
  uses _ p := p.val.toFinset
  delay e j := (I.delay e j : ℝ)

/-- The `k` separately identified parallel copies of each original arc. -/
abbrev ExpandedArc (I : Input) := I.Edge × Fin I.playerCount

/-- A natural-valued flow on the expanded graph, with unit capacities, conservation
at internal vertices and net source outflow exactly `k`. -/
def IsExpandedFlow (I : Input) (f : I.ExpandedArc → ℕ) : Prop :=
  IsArcFeasible (fun a => I.tail a.1) (fun a => I.head a.1)
    (fun _ => 1) I.source I.sink (fun a => (f a : ℝ)) ∧
    -((incidenceMatrix (fun a => I.tail a.1) (fun a => I.head a.1)).mulVec
      (fun a => (f a : ℝ)) I.source) = (I.playerCount : ℝ)

/-- Expanded-flow cost: copy `j` has cost `dₑ(j + 1)`, the corresponding marginal
increment of Rosenthal's potential. -/
def flowCost (I : Input) (f : I.ExpandedArc → ℕ) : ℚ :=
  ∑ a, I.delay a.1 (a.2.val + 1) * (f a : ℚ)

/-- Integral minimum-cost flow among all unit-capacity flows of value `k`. -/
def IsMinimumFlow (I : Input) (f : I.ExpandedArc → ℕ) : Prop :=
  I.IsExpandedFlow f ∧ ∀ g, I.IsExpandedFlow g → I.flowCost f ≤ I.flowCost g

/-- The finite output lists: flow values in arc-major, copy-minor order, followed
by the original-arc indices of the `k` player paths. -/
def encodeSolution (I : Input) (f : I.ExpandedArc → ℕ)
    (p : Fin I.playerCount → I.Path) : List ℕ × List (List ℕ) :=
  ((List.ofFn fun e : I.Edge =>
      List.ofFn fun j : Fin I.playerCount => f (e, j)).flatten,
    List.ofFn fun i => (p i).val.map Fin.val)

end Input

/-- **Polynomial-time pure equilibria in symmetric network congestion games.**
There is one polynomial-time algorithm, under the existing bitstring encodings,
which on every well-formed feasible input computes a minimum-cost integral flow
of value `k` in the graph with `k` parallel unit-capacity copies of each arc, of
costs `dₑ(1), …, dₑ(k)`, and its decomposition into `k` simple player paths.
The copies used on each arc form an initial segment, their cost equals the
profile's Rosenthal potential, and the profile globally minimizes that potential
and is a pure Nash equilibrium. The last implication is Rosenthal's exact-potential
theorem `CongestionGame.isExactPotential_potential`.

This is the finite-input version: nonnegative rational delay tables are supplied
explicitly, and the player count is unary so that constructing and returning `k`
paths has polynomial output size. Rational costs reduce to the source's integer
cost model by positive scaling. Nonnegativity permits removal of circulations
without increasing flow cost; the algorithm selects a minimum flow consisting
entirely of the returned paths, including when zero-cost circulations exist.
Feasibility means that a common source-to-sink path exists. The source states its delays as
integers with no sign condition (Section 2); its min-cost-flow step needs nonnegative costs.

Source: A. Fabrikant, C. Papadimitriou and K. Talwar, "The Complexity of Pure Nash
Equilibria", Proceedings of STOC (2004), Theorem 2. -/
public theorem_wanted exists_polyTime_minimumFlow_pureNash :
    ∃ solve : Input → List ℕ × List (List ℕ),
      MetaMathlibExt.ComplexityTheory.IsPolyTime solve ∧
      ∀ (I : Input) (hI : I.WellFormed) (hpath : Nonempty I.Path),
        ∃ (f : I.ExpandedArc → ℕ) (p : Fin I.playerCount → I.Path),
          solve I = I.encodeSolution f p ∧
          I.IsMinimumFlow f ∧
          (∀ a, f a = if a.2.val < I.game.load p a.1 then 1 else 0) ∧
          (∃ lifted : Fin I.playerCount → List I.ExpandedArc,
            (∀ i, (lifted i).map Prod.fst = (p i).val) ∧
            ∀ a, f a = ∑ i, (lifted i).count a) ∧
          (I.flowCost f : ℝ) = I.game.potential p ∧
          (∀ q, I.game.potential p ≤ I.game.potential q) ∧
          IsPureNash I.game.cost p

end MathlibExt.GameTheory.SymmetricNetworkCongestion
