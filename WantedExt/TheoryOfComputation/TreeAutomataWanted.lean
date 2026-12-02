/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tree automata on infinite trees
-/
module

public import Batteries.Util.ProofWanted
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import CSLibExt.Logics.S2S
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Cslib.TreeAutomataWanted

open Cslib.Logic.S2S

/-!
# Tree automata on infinite trees

For a finite alphabet `A`, an infinite binary tree is a labelling of every node
of the full binary tree (`S2S.Node`, i.e. `List Bool`, with root `[]` and
successors `w ++ [false]` and `w ++ [true]`). A Muller tree automaton has a
finite state type `Q`, an initial state, a transition relation on
`Q × A × Q × Q`, and an accepting family of state sets. A run labels every node
with a state, starts in the initial state, and obeys the transition relation at
every node. Along an infinite path (`ωSequence Bool`, via `take`), the set of
states occurring infinitely often (`infOcc`) must belong to the accepting
family on every path for the run to be successful; the language is the set of
trees with a successful run. Büchi, Rabin and Streett replace the Muller
condition by the corresponding condition on every path (Büchi: meets the accept
set; Rabin: some pair met infinitely/disjoint; Streett: every pair respected).
A parity (Rabin chain) automaton has a chain `E₁ ⊂ F₁ ⊂ … ⊂ Eₙ ⊂ Fₙ` with
success on every path via some `In ∩ Eₖ = ∅` and `In ∩ Fₖ ≠ ∅`, equivalently
the least occurring index is even (with `F₀ = ∅`). A set of trees is
recognizable if it is the language of a Muller tree automaton; Muller, Rabin
and Streett recognize the same sets. Finiteness of `Q` and `A` is built into
the structures. Rabin uses `E` infinite / `F` finite to match the word
convention; the parity chain uses the page's `E` finite / `F` infinite roles.
-/

/-- Infinite (binary) tree over `A`: a map from `S2S.Node` (`{0,1}*`) to `A`.
`T^ω_A` is the type itself (all such maps). -/
abbrev Tree (A : Type*) := Node → A

/-- States occurring infinitely often along a path: `In(ρ|π)` via `infOcc`
of `n ↦ ρ (π.take n)`. -/
def infOnPath {Q : Type*} (ρ : Node → Q) (π : Cslib.ωSequence Bool) : Set Q :=
  (((fun n => ρ (π.take n)) : ℕ → Q) : Cslib.ωSequence Q).infOcc

/-- Muller tree automaton `(Q, A, q₀, Δ, ℱ)` with finite `Q` and `A`. -/
structure MullerTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state `q₀`. -/
  initial : Q
  /-- The transition relation `Δ ⊆ Q × A × Q × Q`. -/
  trans : Set (Q × A × Q × Q)
  /-- The accepting family `ℱ ⊆ 2^Q`. -/
  accept : Set (Set Q)

namespace MullerTreeAutomaton

/-- Run on `t`: labels every node, starts in `q₀`, obeys `Δ` at every node. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = M.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.trans

/-- Successful run: on every infinite path, `In` belongs to `ℱ`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, infOnPath ρ π ∈ M.accept

/-- Accepted trees `T^ω(𝒜)`: trees with a successful run. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (M : MullerTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, M.IsRun t ρ ∧ M.IsSuccessful ρ}

end MullerTreeAutomaton

/-- Büchi tree automaton: accept set `F ⊆ Q`, `In` meets `F` on every path. -/
structure BuchiTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The accepting states. -/
  accept : Set Q

namespace BuchiTreeAutomaton

/-- Run on `t`. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = B.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ B.trans

/-- Successful run: on every path, `In` meets the accept set. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, (infOnPath ρ π ∩ B.accept).Nonempty

/-- Accepted trees. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (B : BuchiTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, B.IsRun t ρ ∧ B.IsSuccessful ρ}

end BuchiTreeAutomaton

/-- Rabin tree automaton: pairs `(E, F)` with `E` infinite / `F` finite on
every path for some pair (matching the word convention). -/
structure RabinTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The Rabin pairs. -/
  accept : Set (Set Q × Set Q)

namespace RabinTreeAutomaton

/-- Run on `t`. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = R.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ R.trans

/-- Successful run: on every path, some pair has `In` meeting `E` and
disjoint from `F`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ p ∈ R.accept,
    (infOnPath ρ π ∩ p.1).Nonempty ∧ infOnPath ρ π ∩ p.2 = ∅

/-- Accepted trees. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (R : RabinTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, R.IsRun t ρ ∧ R.IsSuccessful ρ}

end RabinTreeAutomaton

/-- Streett tree automaton: every pair respected on every path. -/
structure StreettTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The Streett pairs. -/
  accept : Set (Set Q × Set Q)

namespace StreettTreeAutomaton

/-- Run on `t`. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = S.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ S.trans

/-- Successful run: on every path, every pair with `In` meeting `E` also
meets `F`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∀ p ∈ S.accept,
    (infOnPath ρ π ∩ p.1).Nonempty → (infOnPath ρ π ∩ p.2).Nonempty

/-- Accepted trees. -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (S : StreettTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, S.IsRun t ρ ∧ S.IsSuccessful ρ}

end StreettTreeAutomaton

/-- Parity (Rabin chain) tree automaton with chain
`E₁ ⊂ F₁ ⊂ … ⊂ Eₙ ⊂ Fₙ` (page's `E` finite / `F` infinite roles). -/
structure ParityTreeAutomaton (Q A : Type*) [Finite Q] [Finite A] where
  /-- The initial state. -/
  initial : Q
  /-- The transition relation. -/
  trans : Set (Q × A × Q × Q)
  /-- The length `n` of the chain. -/
  n : ℕ
  /-- The `E` sets of the chain. -/
  E : Fin n → Set Q
  /-- The `F` sets of the chain. -/
  F : Fin n → Set Q
  /-- Each `Eᵢ ⊂ Fᵢ`. -/
  chainEF : ∀ i, E i ⊂ F i
  /-- Each `Fᵢ ⊂ Eᵢ₊₁`. -/
  chainFE : ∀ (i : ℕ) (hi : i + 1 < n), F ⟨i, by omega⟩ ⊂ E ⟨i + 1, hi⟩

namespace ParityTreeAutomaton

/-- Run on `t`. -/
def IsRun {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (t : Tree A) (ρ : Node → Q) : Prop :=
  ρ [] = P.initial ∧
    ∀ w : Node, (ρ w, t w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ P.trans

/-- Successful run via the chain: on every path, some `k` has
`In ∩ Eₖ = ∅` and `In ∩ Fₖ ≠ ∅`. -/
def IsSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ k : Fin P.n,
    infOnPath ρ π ∩ P.E k = ∅ ∧ (infOnPath ρ π ∩ P.F k).Nonempty

/-- States of parity index `j` with `F₀ = ∅`: `Eᵢ\Fᵢ₋₁` indexed `2i-1`,
`Fᵢ\Eᵢ` indexed `2i`, outside `Fₙ` indexed `2n+1`. -/
def parityCell {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (j : ℕ) : Set Q :=
  if j = 0 then ∅
  else if j = 2 * P.n + 1 then
    if h : 0 < P.n then Set.univ \ P.F ⟨P.n - 1, by omega⟩ else Set.univ
  else if j % 2 = 1 then
    let i := (j - 1) / 2
    if h : i < P.n then
      let Ei := P.E ⟨i, h⟩
      let Fprev : Set Q := if hi0 : i = 0 then ∅ else P.F ⟨i - 1, by omega⟩
      Ei \ Fprev
    else ∅
  else
    let i := j / 2 - 1
    if h : i < P.n then P.F ⟨i, h⟩ \ P.E ⟨i, h⟩ else ∅

/-- Successful run via least index even on every path (equivalent form). -/
def IsIndexSuccessful {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) (ρ : Node → Q) : Prop :=
  ∀ π : Cslib.ωSequence Bool, ∃ i : ℕ,
    (infOnPath ρ π ∩ P.parityCell (2 * i)).Nonempty ∧
    ∀ (j : ℕ), j < 2 * i → infOnPath ρ π ∩ P.parityCell j = ∅

/-- Accepted trees (via the chain condition). -/
def language {Q A : Type*} [Finite Q] [Finite A]
    (P : ParityTreeAutomaton Q A) : Set (Tree A) :=
  {t | ∃ ρ, P.IsRun t ρ ∧ P.IsSuccessful ρ}

end ParityTreeAutomaton

/-- Recognizable set of trees: the language of a Muller tree automaton. -/
def IsRecognizable {A : Type*} [Finite A] (K : Set (Tree A)) : Prop :=
  ∃ (Q : Type*) (_ : Finite Q) (M : MullerTreeAutomaton Q A), M.language = K

/-- Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut
für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint
of the chapter in G. Rozenberg and A. Salomaa (eds.), Handbook of Formal
Languages, vol. 3, Springer, 1997; numbering of the preprint): Section 2.1
(infinite trees), Definition 6.1 (Muller tree automata), Definition 6.4 (Rabin
chain or parity tree automata) and the remarks after Definition 6.1. -/
public theorem_wanted muller_rabin_streett_tree_wanted :
    (∀ (A : Type*) [Finite A] (K : Set (Tree A)),
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (R : RabinTreeAutomaton Q A),
          R.language = K) ∧
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (S : StreettTreeAutomaton Q A),
          S.language = K)) ∧
    (∀ (Q A : Type*) [Finite Q] [Finite A]
      (P : ParityTreeAutomaton Q A) (ρ : Node → Q),
      P.IsSuccessful ρ ↔ P.IsIndexSuccessful ρ)

end Cslib.TreeAutomataWanted
