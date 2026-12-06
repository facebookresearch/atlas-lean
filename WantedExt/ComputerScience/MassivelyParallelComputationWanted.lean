/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Cslib.MassivelyParallelComputation

/-- A word has `w` bits; persistent local memory holds at most `S` words. -/
def Memory (w S : ℕ) := { data : List (Fin (2 ^ w)) // data.length ≤ S }

/-- One memory per machine. -/
def Configuration (w S M : ℕ) := Fin M → Memory w S

/-- Local computation produces new memory and outgoing words. Delivery updates memory only
    after all machines have chosen their outgoing messages. Neither phase charges local time. -/
structure LocalProgram (w S M : ℕ) where
  compute : Fin M → Memory w S → Memory w S × (Fin M → List (Fin (2 ^ w)))
  deliver : Fin M → Memory w S → List (Fin (2 ^ w)) → Memory w S

/-- Total word count across an indexed collection of messages. -/
def messageWords {w M : ℕ} (messages : Fin M → List (Fin (2 ^ w))) : ℕ :=
  ((List.finRange M).map fun i => (messages i).length).sum

/-- Concatenate messages in sender order, without imposing an arrival-order dependency. -/
def incoming {w M : ℕ} (messages : Fin M → Fin M → List (Fin (2 ^ w)))
    (recipient : Fin M) : List (Fin (2 ^ w)) :=
  ((List.finRange M).map fun sender => messages sender recipient).flatten

/-- Near-linear means linear times a fixed power of a logarithm. `size + 2` handles small inputs. -/
def NearLinear (size memory : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, Asymptotics.IsBigO Filter.atTop (fun i => (memory i : ℝ))
    (fun i => (size i : ℝ) * (Nat.log 2 (size i + 2) + 1 : ℝ) ^ k)

/-- A fixed polynomial upper bound, allowing arbitrary fixed degree. -/
def PolynomialMemory (size memory : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, Asymptotics.IsBigO Filter.atTop (fun i => (memory i : ℝ))
    (fun i => (size i : ℝ) ^ k)

/-- The model's interfaces; the wanted construction below specifies their meaning. Graph
    resources use separate vertex and edge counts, whereas global regimes use input words. -/
structure Model where
  wordBits : ℕ → ℕ
  communicationConstant : ℕ
  resources : ℕ → ℕ → ℕ → Prop
  round : (N S M : ℕ) → LocalProgram (wordBits N) S M →
    Configuration (wordBits N) S M → Configuration (wordBits N) S M → Prop
  graphResources : ℕ → ℕ → ℕ → ℕ → Prop
  graphInput : (n : ℕ) → List (Fin n × Fin n) → List ℕ
  nearLinearGlobal : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  polynomialGlobal : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  stronglySuperlinear : (ℕ → ℕ → ℕ) → Prop
  nearLinearLocal : (ℕ → ℕ → ℕ) → Prop
  stronglySublinear : (ℕ → ℕ → ℕ) → Prop
  roundComplexity : (N S M : ℕ) → List (Configuration (wordBits N) S M) → ℕ

/-- **The massively parallel computation model.** Construct an MPC model with logarithmic
word width, sufficient for identifiers and counters up to the input size, local memory `S`,
and any machine count `M` with `N ≤ M * S`. Global memory is a separate resource: near-linear
and polynomial global memory are classifications, not restrictions on all executions.
Every synchronous round consists of unrestricted local computation followed by delivery;
a single model-wide constant bounds both sent and received words by a multiple of `S`.
Graph inputs enumerate vertices and edge endpoints in `n + 2*m` words. The word/bit distinction
is essential: labelled perfect matchings already require order `n * log n` bits.
The three graph-local regimes are powers `n^(1+ε)` for fixed `ε > 0`, near-linear in `n`,
and `n^α` for fixed `0 < α < 1`. Power capacities are rounded up to whole words; regime
conditions are eventual in `n` and uniform in `m`. An execution's cost counts its rounds,
with its initial configuration contributing no round. Positive local capacity makes `N/S`
meaningful; no positivity of the graph size or near-linear global-memory restriction is added.

Sources: Karloff, Suri and Vassilvitskii, *A Model of Computation for MapReduce*, SODA 2010;
Beame, Koutris and Suciu, *Communication Steps for Parallel Query Processing*, PODS 2013,
J. ACM 64(6), 2017; Ghaffari, Kuhn and Uitto, *Conditional Hardness Results for Massively
Parallel Computation from Distributed Lower Bounds*, FOCS 2019, §1.1; Behnezhad, Dhulipala,
Esfandiari, Łącki and Mirrokni, *Near-Optimal Massively Parallel Graph Connectivity*,
FOCS 2019, arXiv:1910.05385, §1. -/
def_wanted massivelyParallelComputationModel :
    { model : Model //
      (∀ N, N < 2 ^ model.wordBits N) ∧
      Asymptotics.IsBigO Filter.atTop (fun N => (model.wordBits N : ℝ))
        (fun N => (Nat.log 2 (N + 2) + 1 : ℝ)) ∧
      0 < model.communicationConstant ∧
      (∀ N S M, model.resources N S M ↔ 0 < S ∧ N ≤ M * S) ∧
      (∀ N S M program before after,
        model.round N S M program before after ↔
          model.resources N S M ∧
          ∃ computed : Fin M → Memory (model.wordBits N) S,
          ∃ messages : Fin M → Fin M → List (Fin (2 ^ model.wordBits N)),
            (∀ i, program.compute i (before i) = (computed i, messages i)) ∧
            (∀ i, messageWords (messages i) ≤ model.communicationConstant * S) ∧
            (∀ j, messageWords (fun i => messages i j) ≤ model.communicationConstant * S) ∧
            (∀ j, after j = program.deliver j (computed j) (incoming messages j))) ∧
      (∀ n m S M, model.graphResources n m S M ↔ model.resources (n + 2 * m) S M) ∧
      (∀ n edges, model.graphInput n edges =
        ((List.finRange n).map Fin.val) ++
          (edges.map fun e => [e.1.val, e.2.val]).flatten) ∧
      (∀ n edges, (model.graphInput n edges).length = n + 2 * edges.length ∧
        ∀ x ∈ model.graphInput n edges, x < 2 ^ model.wordBits (n + 2 * edges.length)) ∧
      (∀ N S M, model.nearLinearGlobal N S M ↔ NearLinear N (fun i => M i * S i)) ∧
      (∀ N S M, model.polynomialGlobal N S M ↔ PolynomialMemory N (fun i => M i * S i)) ∧
      (∀ S, model.stronglySuperlinear S ↔
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in Filter.atTop, ∀ m,
          S n m = ⌈(n : ℝ) ^ (1 + ε)⌉₊) ∧
      (∀ S, model.nearLinearLocal S ↔
        ∃ k c : ℕ, ∀ᶠ n in Filter.atTop, ∀ m,
          S n m ≤ c * n * (Nat.log 2 (n + 2) + 1) ^ k) ∧
      (∀ S, model.stronglySublinear S ↔
        ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ n in Filter.atTop, ∀ m,
          S n m = ⌈(n : ℝ) ^ α⌉₊) ∧
      (∀ N S M (program : LocalProgram (model.wordBits N) S M) initial states,
        List.IsChain (model.round N S M program) (initial :: states) →
          model.roundComplexity N S M (initial :: states) = states.length) }

end Cslib.MassivelyParallelComputation
