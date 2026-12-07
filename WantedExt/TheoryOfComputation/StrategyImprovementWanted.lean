/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.ParityDeterminacy
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Nat.Bits
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace Cslib.StrategyImprovementWanted

open Cslib.Games Cslib.Games.ParityGame

/-- Priority counts, together with the greatest evaluation of an infinite play. -/
inductive Evaluation (d : ℕ) where
  | finite : (Fin (d + 1) → ℕ) → Evaluation d
  | top : Evaluation d

/-- Comparison at the greatest differing priority, reversing odd components. -/
def evaluationLt {d : ℕ} : Evaluation d → Evaluation d → Prop
  | .finite a, .finite b =>
      ∃ p, (∀ q, p < q → a q = b q) ∧
        ((Even p.val ∧ a p < b p) ∨ (Odd p.val ∧ b p < a p))
  | .finite _, .top => True
  | _, _ => False

instance {d : ℕ} : LT (Evaluation d) := ⟨evaluationLt⟩
instance {d : ℕ} : LE (Evaluation d) := ⟨fun a b => a = b ∨ a < b⟩

/-- Prepending a vertex adds one occurrence of its priority. -/
def extend {d : ℕ} (p : ℕ) : Evaluation d → Evaluation d
  | .top => .top
  | .finite a => .finite (fun q => a q + if q.val = p then 1 else 0)

/-- Eve chooses a legal successor or stops, with no choices at Adam's vertices. -/
structure StopStrategy {Pos : Type*} (G : ParityGame Pos) where
  next : {v // G.owner v = .even} → Option Pos
  legal : ∀ v w, next v = some w → G.Move v.val w

def alwaysStop {Pos : Type*} (G : ParityGame Pos) : StopStrategy G :=
  ⟨fun _ => none, by intro v w h; cases h⟩

def allows {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G) (v w : Pos) : Prop :=
  G.Move v w ∧ ∀ h : G.owner v = .even, σ.next ⟨v, h⟩ = some w

def stops {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G) (v : Pos) : Prop :=
  ∃ h : G.owner v = .even, σ.next ⟨v, h⟩ = none

def consistent {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G)
    (π : Cslib.ωSequence Pos) : Prop :=
  ∀ i, ∀ h : G.owner (π i) = .even, σ.next ⟨π i, h⟩ = some (π (i + 1))

/-- All legal consistent infinite plays, with unrestricted choices by Adam, satisfy parity. -/
def Admissible {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G) : Prop :=
  ∀ π, G.IsPlay π → consistent σ π → G.WonBy .even π

def StoppedPlay {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G)
    (v : Pos) (path : List Pos) : Prop :=
  path.head? = some v ∧ path.IsChain (allows σ) ∧
    ∃ w, path.getLast? = some w ∧ stops σ w

/-- Count every vertex of a stopped play, including the vertex at which Eve stops. -/
def stoppedEvaluation {Pos : Type*} (G : ParityGame Pos) (d : ℕ)
    (path : List Pos) : Evaluation d :=
  .finite (fun p => (path.filter fun v => G.priority v = p.val).length)

/-- Possible outcomes cover every history-dependent Adam response. -/
def evaluations {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G)
    (d : ℕ) (v : Pos) : Set (Evaluation d) :=
  {e | (∃ path, StoppedPlay σ v path ∧ e = stoppedEvaluation G d path) ∨
    (e = .top ∧ ∃ π, G.IsPlay π ∧ π 0 = v ∧ consistent σ π)}

def HasValues {Pos : Type*} {G : ParityGame Pos} (σ : StopStrategy G)
    {d : ℕ} (V : Pos → Evaluation d) : Prop :=
  ∀ v, IsGLB (evaluations σ d v) (V v)

/-- Simple cycles wholly owned by Adam whose greatest priority is odd. -/
def OddAdamCycle {Pos : Type*} (G : ParityGame Pos) (v : Pos) : Prop :=
  ∃ path : List Pos, path.head? = some v ∧ path.Nodup ∧ path.IsChain G.Move ∧
    (∃ w, path.getLast? = some w ∧ G.Move w v) ∧
    (∀ w ∈ path, G.owner w = .odd) ∧
    ∃ m ∈ path, Odd (G.priority m) ∧ ∀ w ∈ path, G.priority w ≤ G.priority m

def removed {Pos : Type*} (G : ParityGame Pos) : Set Pos :=
  G.attractor .odd {v | OddAdamCycle G v}

/-- Seriality of the induced arena after preprocessing. -/
def ResidualSerial {Pos : Type*} (G : ParityGame Pos) : Prop :=
  ∀ v, v ∉ removed G → ∃ w, w ∉ removed G ∧ G.Move v w

def residualGame {Pos : Type*} (G : ParityGame Pos) (h : ResidualSerial G) :
    ParityGame {v // v ∉ removed G} where
  owner v := G.owner v.val
  priority v := G.priority v.val
  Move v w := G.Move v.val w.val
  serial v := by
    obtain ⟨w, hw, hm⟩ := h v.val v.property
    exact ⟨⟨w, hw⟩, hm⟩

def Improving {Pos : Type*} (G : ParityGame Pos) {d : ℕ}
    (V : Pos → Evaluation d) (u v : Pos) : Prop :=
  G.owner u = .even ∧ G.Move u v ∧ V u < extend (G.priority u) (V v)

/-- A partial successor function selects at most one improving edge per Eve vertex. -/
def Switches {Pos : Type*} {G : ParityGame Pos} (σ σ' : StopStrategy G)
    {d : ℕ} (V : Pos → Evaluation d) : Prop :=
  ∃ selected : {u // G.owner u = .even} → Option Pos,
    (∃ u w, selected u = some w) ∧ ∀ u,
      match selected u with
      | none => σ'.next u = σ.next u
      | some w => Improving G V u.val w ∧ σ'.next u = some w

def EdgeStable {Pos : Type*} (G : ParityGame Pos) {d : ℕ}
    (V : Pos → Evaluation d) : Prop :=
  ∀ u v, ¬ Improving G V u v

/-- Stability includes the stopping move of the extended game. -/
def NoImproving {Pos : Type*} (G : ParityGame Pos) {d : ℕ}
    (V : Pos → Evaluation d) : Prop :=
  EdgeStable G V ∧ ∀ u, G.owner u = .even →
    ¬ V u < stoppedEvaluation G d [u]

def RunWithValues {Pos : Type*} {G : ParityGame Pos} {d : ℕ}
    (ss : List (StopStrategy G)) (V : StopStrategy G → Pos → Evaluation d) : Prop :=
  (∀ σ ∈ ss, Admissible σ ∧ HasValues σ (V σ)) ∧
    ss.IsChain (fun σ σ' => Switches σ σ' (V σ))

def TerminalRun {Pos : Type*} (G : ParityGame Pos) (d : ℕ)
    (ss : List (StopStrategy G)) : Prop :=
  ss.head? = some (alwaysStop G) ∧ ∃ V : StopStrategy G → Pos → Evaluation d,
    RunWithValues ss V ∧ ∃ σ, ss.getLast? = some σ ∧ NoImproving G (V σ)

noncomputable def strategyBound {Pos : Type*} [Finite Pos] (G : ParityGame Pos) : ℕ := by
  classical
  letI := Fintype.ofFinite Pos
  exact (Fintype.card Pos + 1) ^ Fintype.card {u // G.owner u = .even}

/-- Progress, optimality, and termination on the stopping extension. -/
def ImprovementSpecification {Pos : Type*} [Finite Pos] (G : ParityGame Pos) (d : ℕ) :
    Prop :=
  Admissible (alwaysStop G) ∧
  (∀ σ : StopStrategy G, Admissible σ → ∃ V : Pos → Evaluation d, HasValues σ V) ∧
  (∀ (σ σ' : StopStrategy G) (V : Pos → Evaluation d),
    Admissible σ → HasValues σ V → Switches σ σ' V →
      Admissible σ' ∧ ∃ V' : Pos → Evaluation d, HasValues σ' V' ∧
        (∀ v, V v ≤ V' v) ∧ ∃ v, V v < V' v) ∧
  (∀ (σ : StopStrategy G) (V : Pos → Evaluation d),
    Admissible σ → HasValues σ V → NoImproving G V →
      (∀ (τ : StopStrategy G) (W : Pos → Evaluation d),
        Admissible τ → HasValues τ W → ∀ v, W v ≤ V v) ∧
      (∀ v, V v = .top ↔ v ∈ G.WinningRegion .even) ∧
      ∃ s : G.PositionalStrategy .even,
        (∀ (u : {u // G.owner u = .even}) w, σ.next u = some w → s.next u.val = w) ∧
        ∀ v, WinsFrom s v ↔ v ∈ G.WinningRegion .even) ∧
  (∀ (ss : List (StopStrategy G)) (V : StopStrategy G → Pos → Evaluation d),
    ss.head? = some (alwaysStop G) → RunWithValues ss V →
      ∀ σ ∈ ss, EdgeStable G (V σ) → NoImproving G (V σ)) ∧
  (∀ (ss : List (StopStrategy G)) (V : StopStrategy G → Pos → Evaluation d),
    RunWithValues ss V → ss.length ≤ strategyBound G) ∧
  ∃ ss, TerminalRun G d ss

/-- Self-delimiting binary naturals: unary bit length, a separator, then the bits. -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

def encodeGame {n : ℕ} (G : ParityGame (Fin n)) [DecidableRel G.Move]
    (d : ℕ) : List Bool :=
  encodeNat n ++ encodeNat d ++ (List.finRange n).flatMap (fun v =>
    (G.owner v == .even) :: (encodeNat (G.priority v) ++
      (List.finRange n).map (fun w => decide (G.Move v w))))

noncomputable def encodeStrategy {n : ℕ} (G : ParityGame (Fin n))
    (h : ResidualSerial G) (σ : StopStrategy (residualGame G h)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun u =>
    if hu : u ∉ removed G ∧ G.owner u = .even then
      encodeNat (match σ.next ⟨⟨u, hu.1⟩, hu.2⟩ with
        | none => 0
        | some w => w.val.val + 1)
    else encodeNat 0

/-- Output includes the preprocessing mask, the improvement trace, and Eve's region. -/
noncomputable def encodeResult {n : ℕ} (G : ParityGame (Fin n))
    (h : ResidualSerial G) (ss : List (StopStrategy (residualGame G h)))
    (winner : Fin n → Bool) : List Bool := by
  classical
  exact (List.finRange n).map (fun v => decide (v ∈ removed G)) ++
    encodeNat ss.length ++ ss.flatMap (encodeStrategy G h) ++
    (List.finRange n).map winner

/-- Exact number of single-cell moves or writes, on a fixed three-symbol alphabet. -/
def MachineRun {q : ℕ}
    (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1)))
    (input output : List Bool) (t : ℕ) : Prop :=
  ∃ final : Turing.TM0.Cfg (Option Bool) (Fin (q + 1)),
    ((fun c => c.bind (Turing.TM0.step M))^[t])
      (some (Turing.TM0.init (input.map some))) = some final ∧
    Turing.TM0.step M final = none ∧
    final.Tape.right₀ = Turing.ListBlank.mk (output.map some)

/-- Stopping-based strategy improvement solves finite max-even parity games. Eve's admissible
positional strategies have infima over all Adam responses. Removing Adam's attractor to odd-maximal
Adam-only cycles makes always stopping admissible. Every nonempty legal simultaneous improvement
preserves admissibility and strictly progresses; a strategy with no improving edge is optimal and
its top-valued positions are exactly Eve's winning region. Stability includes the added stopping
move; along runs from always stopping, absence of improving continuation edges already implies
this full stability. Every improvement run has at most the
number of Eve strategies, and a terminal run exists. A uniform finite-state, three-symbol Turing
machine computes the removed region, such a terminal run, and the winning region within
`2 ^ (c * (input.length + 1) ^ k)` moves or writes, including preprocessing and valuation work.

Priorities are `0, …, d`; move labels use the source priority, and stopping counts its final vertex.
The input uses a Boolean adjacency matrix and self-delimiting binary priorities; `Fin n` covers
all finite arenas by relabelling. The residual game's winning region is identified with the
original region, and its terminal stopping strategy is completed to an original positional
strategy. Positional determinacy is the proved prerequisite
`ParityGame.mem_winningRegion_or_mem_winningRegion_opponent`.

Source: N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge
University Press, 2026, doi:10.1017/9781009500678, Chapter 2 (J. Fearnley and N. Fijalkow),
Section 2.3, Theorem 2.3 and Lemmas 2.4–2.7 (numbering of arXiv:2305.10546v2). -/
public theorem_wanted parity_strategy_improvement_wanted :
  ∃ (q c k : ℕ) (M : Turing.TM0.Machine (Option Bool) (Fin (q + 1))),
    0 < c ∧ 0 < k ∧
    ∀ (n d : ℕ) (G : ParityGame (Fin n)) [DecidableRel G.Move]
      (hbound : ∀ v, G.priority v ≤ d),
      ∃ (h : ResidualSerial G)
        (ss : List (StopStrategy (residualGame G h))) (winner : Fin n → Bool) (t : ℕ),
        (∀ v ∈ removed G, v ∈ G.WinningRegion .odd) ∧
        (∀ v : {v // v ∉ removed G},
          v ∈ (residualGame G h).WinningRegion .even ↔ v.val ∈ G.WinningRegion .even) ∧
        ImprovementSpecification (residualGame G h) d ∧
        TerminalRun (residualGame G h) d ss ∧
        (∀ v, winner v = true ↔ v ∈ G.WinningRegion .even) ∧
        (∃ σ, ss.getLast? = some σ ∧ ∃ s : G.PositionalStrategy .even,
          (∀ (u : {u // (residualGame G h).owner u = .even}) w,
            σ.next u = some w → s.next u.val.val = w.val) ∧
          ∀ v, WinsFrom s v ↔ winner v = true) ∧
        t ≤ 2 ^ (c * ((encodeGame G d).length + 1) ^ k) ∧
        MachineRun M (encodeGame G d) (encodeResult G h ss winner) t

end Cslib.StrategyImprovementWanted
