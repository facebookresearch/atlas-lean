/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.Finset.Card

/-!
# Ancestral selection graph of a sample

The state, events and rates of the backward-in-time random graph of potential ancestral
lines in the diffusion limit of the two-type Moran model with selection and mutation.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralSelectionGraph

open scoped NNReal

/-- **Event kinds of the ancestral selection graph.**
A backward event kind in the ancestral selection graph: branching of a line into its
incoming and continuing branches, coalescence of two lines into their common parent line,
a mutation mark of destination type `0` or `1` placed on a line, or an idle filler event
emitted after the graph freezes. Lines are addressed by persistent labels. -/
inductive ASGChannel
  | branch (line : ℕ)
  | coalesce (line₁ line₂ : ℕ)
  | mutation (line : ℕ) (type : Fin 2)
  | idle
  deriving DecidableEq

instance : MeasurableSpace ASGChannel := ⊤

/-- **Event streams of the ancestral selection graph.**
A backward ancestral-selection-graph stream: the infinite sequence of backward event
times with their event kinds, read from the sampling moment. -/
abbrev ASGStream := ℕ → ℝ≥0 × ASGChannel

/-- **State of the ancestral selection graph.**
The state of the ancestral selection graph after resolving some backward events: the
set of active line labels and the next fresh label. -/
structure ASGState where
  active : Finset ℕ
  nextFresh : ℕ
  deriving DecidableEq

/-- **Initial state for a sample of `n` lines.**
The initial state for a sample of `n` individuals: one active line per sampled
individual, labelled `0, …, n - 1`. -/
def asgInitial (n : ℕ) : ASGState :=
  ⟨Finset.range n, n⟩

/-- **Update of the graph state by one event.**
The effect of one backward event on the graph state. Branching of an active line `i`
replaces it by two fresh lines, the incoming branch taking label `nextFresh` and the
continuing branch taking `nextFresh + 1`. Coalescence of two distinct active lines replaces
them by one fresh parent line. Mutation marks, idle events and events addressing absent
labels leave the state unchanged. -/
def asgUpdate (s : ASGState) (e : ASGChannel) : ASGState :=
  match e with
  | .branch i =>
      if i ∈ s.active then
        ⟨insert (s.nextFresh + 1) (insert s.nextFresh (s.active.erase i)),
          s.nextFresh + 2⟩
      else s
  | .coalesce i j =>
      if i ∈ s.active ∧ j ∈ s.active ∧ i ≠ j then
        ⟨insert s.nextFresh ((s.active.erase i).erase j), s.nextFresh + 1⟩
      else s
  | .mutation _ _ => s
  | .idle => s

/-- **Graph state after the first `m` events.**
The graph state after resolving the first `m` backward events of the stream. -/
def asgStateAfter (n : ℕ) (g : ASGStream) : ℕ → ASGState
  | 0 => asgInitial n
  | m + 1 => asgUpdate (asgStateAfter n g m) (g m).2

/-- **Number of active lines after the first `m` events.**
The number of active ancestral lines after the first `m` backward events. -/
def asgLineCount (n : ℕ) (g : ASGStream) (m : ℕ) : ℕ :=
  (asgStateAfter n g m).active.card

/-- **Holding time before an event.**
The holding time before event `m`: the first event time for `m = 0`, and the gap since
the previous event time otherwise. -/
noncomputable def asgHolding (g : ASGStream) (m : ℕ) : ℝ≥0 :=
  match m with
  | 0 => (g 0).1
  | m + 1 => (g (m + 1)).1 - (g m).1

/-- **Total event rate with `k` active lines.**
The total genuine-event rate while `k` lines are active, for scaled selection
coefficient `σ` and scaled mutation rate `ϑ`: `k * σ` for branching, `k * (k - 1) / 2` for
coalescence, and `k * ϑ` for mutation. -/
noncomputable def asgTotalRate (σ ϑ : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * σ + ((k * (k - 1) / 2 : ℕ) : ℝ≥0) + (k : ℝ≥0) * ϑ

/-- **Frozen ancestral selection graph.**
The graph is frozen when no genuine graph event can occur: the total event rate at the
current line count vanishes. -/
noncomputable def asgFrozen (σ ϑ : ℝ≥0) (s : ASGState) : Prop :=
  asgTotalRate σ ϑ s.active.card = 0

/-- **Rate of an ancestral selection graph event.**
The rate of a backward event in state `s`: `σ` for branching each active line, `1` for
coalescing each unordered active pair (canonical representative `i < j`), `ϑ * ν a` for a
mutation mark of type `a` on each active line, `1` for the idle filler when frozen, and
`0` for stale events. -/
noncomputable def asgEventRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (s : ASGState) :
    ASGChannel → ℝ≥0 := by
  classical
  exact fun
    | .branch i => if i ∈ s.active then σ else 0
    | .coalesce i j => if i ∈ s.active ∧ j ∈ s.active ∧ i < j then 1 else 0
    | .mutation i a => if i ∈ s.active then ϑ * ν a else 0
    | .idle => if asgFrozen σ ϑ s then 1 else 0

/-- **Holding-time rate of the ancestral selection graph.**
The holding-time rate in state `s`: the total genuine-event rate, or `1` for idle
filler events once frozen. -/
noncomputable def asgStepRate (σ ϑ : ℝ≥0) (s : ASGState) : ℝ≥0 := by
  classical
  exact if asgFrozen σ ϑ s then 1 else asgTotalRate σ ϑ s.active.card

/-- **Jump probability of an ancestral selection graph event.**
The conditional probability of event kind `e` as the next backward event in state `s`:
its rate over the holding-time rate. -/
noncomputable def asgJumpProb (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (s : ASGState)
    (e : ASGChannel) : ℝ≥0 :=
  asgEventRate σ ϑ ν s e / asgStepRate σ ϑ s

/-- **Graph state before an event of a kind prefix.**
The graph state just before event `j` of a candidate kind-prefix `κ`: the initial state
updated by the earlier kinds of the prefix in order. -/
def asgPrefixStateBefore (n m : ℕ) (κ : Fin m → ASGChannel) (j : Fin (m + 1)) :
    ASGState :=
  ((List.ofFn κ).take j.val).foldl asgUpdate (asgInitial n)

end Domains.Biology.PopulationGenetics.AncestralSelectionGraph
