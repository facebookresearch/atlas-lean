/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Erdős Problem 872
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter

namespace OpenConjectures.NumberTheory.ErdosProblem872

/-! Source record `FC-ErdosProblem872`, ported from FormalConjectures
`ErdosProblems/872.lean` and checked against erdosproblems.com/872.
The game definitions are ported; API/proved lemmas
(`mem_legalMoves`, `gameValueAux_le`, `trivial_upper_bound`) are not.
The `answer` placeholder wrappers are dropped. Prolonger moves first,
following the forum convention for this saturation game (the
Shortener-first value may differ; see the registry gap). The minimax
API below is the entry-local executable formalization of the game
rules, exercised directly by the targets. Status: mixed. The `(1-ε)n/2`
lower bound is refuted (Shortener guarantees `(23/48+o(1))n` under
Prolonger-first, per erdosproblems.com/872); the linear bound and prime
question remain open. -/

noncomputable section

/-- A primitive subset of `{2, …, n}`: no element divides another. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/-- A game position: claimed set and unclaimed pool. -/
structure GamePos (n : ℕ) where
  /-- The numbers claimed so far. -/
  claimed : Finset ℕ
  /-- The unclaimed numbers still available. -/
  pool : Finset ℕ

/-- Legal moves: pool elements preserving primitiveness. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- Apply a move: claim `x`, erase it from the pool. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- The empty starting position on `{2, …, n}`. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Finite minimax recursion with explicit fuel. -/
def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

/-- Minimax value from `p` with Prolonger to move. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- The primitive-set game length on `{2, …, n}`. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

private lemma legalMoves_empty :
    legalMoves (⟨∅, ∅⟩ : GamePos 6) = ∅ := by
  classical
  ext x
  change x ∈ (∅ : Finset ℕ).filter _ ↔ x ∈ ∅
  simp

private lemma legalMoves_singleton :
    legalMoves (⟨∅, {2}⟩ : GamePos 2) = {2} := by
  classical
  ext x
  simp [legalMoves, IsPrimitive]

private lemma legalMoves_start :
    legalMoves (⟨∅, {2, 3, 6}⟩ : GamePos 6) = {2, 3, 6} := by
  classical
  ext x
  simp [legalMoves, IsPrimitive]
  omega

private lemma legalMoves_after_two :
    legalMoves (⟨{2}, {3, 6}⟩ : GamePos 6) = {3} := by
  classical
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have hx' : x ∈ ({3, 6} : Finset ℕ) ∧ IsPrimitive 6 (insert x ({2} : Finset ℕ)) :=
      Finset.mem_filter.mp hx
    obtain ⟨hmem, hI⟩ := hx'
    obtain ⟨_, hP⟩ := hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exact (hP 2 (by decide) 6 (by decide) (by decide) (by decide)).elim
  · rintro rfl
    have hmem : (3 : ℕ) ∈ ({3, 6} : Finset ℕ) := by decide
    have hI : IsPrimitive 6 (insert 3 ({2} : Finset ℕ)) := by
      refine ⟨by decide, ?_⟩
      intro a ha b hb hne hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact absurd hdvd (by decide)
      · exact absurd hdvd (by decide)
      · exact (hne rfl).elim
    exact Finset.mem_filter.mpr ⟨hmem, hI⟩

private lemma legalMoves_after_three :
    legalMoves (⟨{3}, ({2, 3, 6} : Finset ℕ).erase 3⟩ : GamePos 6) = {2} := by
  classical
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have hx' : x ∈ (({2, 3, 6} : Finset ℕ).erase 3) ∧
        IsPrimitive 6 (insert x ({3} : Finset ℕ)) :=
      Finset.mem_filter.mp hx
    obtain ⟨hmem, hI⟩ := hx'
    obtain ⟨_, hP⟩ := hI
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨hne, rfl | rfl | rfl⟩
    · rfl
    · exact (hne rfl).elim
    · exact (hP 3 (by decide) 6 (by decide) (by decide) (by decide)).elim
  · rintro rfl
    have hmem : (2 : ℕ) ∈ ((({2, 3, 6} : Finset ℕ).erase 3)) := by decide
    have hI : IsPrimitive 6 (insert 2 ({3} : Finset ℕ)) := by
      refine ⟨by decide, ?_⟩
      intro a ha b hb hne hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact absurd hdvd (by decide)
      · exact absurd hdvd (by decide)
      · exact (hne rfl).elim
    exact Finset.mem_filter.mpr ⟨hmem, hI⟩

private lemma legalMoves_after_six :
    legalMoves (⟨{6}, ({2, 3, 6} : Finset ℕ).erase 6⟩ : GamePos 6) = ∅ := by
  classical
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx' : x ∈ ((({2, 3, 6} : Finset ℕ).erase 6)) ∧
      IsPrimitive 6 (insert x ({6} : Finset ℕ)) :=
    Finset.mem_filter.mp hx
  obtain ⟨hmem, hI⟩ := hx'
  obtain ⟨_, hP⟩ := hI
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with ⟨hne, rfl | rfl | rfl⟩
  · exact (hP 2 (by decide) 6 (by decide) (by decide) (by decide)).elim
  · exact (hP 3 (by decide) 6 (by decide) (by decide) (by decide)).elim
  · exact (hne rfl).elim

-- Focused executable boundary checks for the entry-local minimax API.
example : gameValueAux 3 true (⟨∅, ∅⟩ : GamePos 6) = 0 := by
  simp [gameValueAux, legalMoves_empty]

example : gameValueAux 1 true (⟨∅, {2}⟩ : GamePos 2) = 1 := by
  simp [gameValueAux, legalMoves_singleton, applyMove]

example : gameValueAux 2 true (⟨∅, {2, 3, 6}⟩ : GamePos 6) = 2 := by
  norm_num [gameValueAux, legalMoves_start, legalMoves_after_two,
    legalMoves_after_three, legalMoves_after_six, applyMove]

example : gameValueAux 2 false (⟨∅, {2, 3, 6}⟩ : GamePos 6) = 1 := by
  norm_num [gameValueAux, legalMoves_start, legalMoves_after_two,
    legalMoves_after_three, legalMoves_after_six, applyMove]

end

/-- Linear lower bound on the game length (open). -/
def linearBound : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n

/-- The `(1-ε)n/2` lower bound (refuted). -/
def halfBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2

/-- Its refutation (companion). -/
def disprovedHalf : Prop := ¬ halfBound

/-- Maximal primitive sets are at least as large as the prime initial
segment (open). -/
def primeQuestion : Prop :=
  ∀ n ≥ 2, ∀ A : Finset ℕ, Maximal (IsPrimitive n) A →
    ((Finset.Icc 2 n).filter Nat.Prime).card ≤ A.card

end OpenConjectures.NumberTheory.ErdosProblem872
