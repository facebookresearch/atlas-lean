/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.ContextFree.Parikh
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.NFA
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

namespace Cslib.ParikhAutomataInfiniteWordsWanted

open scoped BigOperators

/-- Coordinatewise binary encoding, with digits in little-endian order. -/
def binaryVector {d : ℕ} (v : Fin d → ℕ) : Fin d → List ℕ :=
  fun i => Nat.digits 2 (v i)

/-- A Parikh automaton over a finite alphabet and finite state set, in positive
dimension. Its vector alphabet is finite and its underlying NFA has exactly one
initial state. The semilinear constraint is supplied as finitely many base/period
lists; their vectors, and the transition vectors, use `binaryVector` as their
input encoding. -/
structure PA (Symbol Q : Type*) [Fintype Symbol] [Fintype Q] (d : ℕ) where
  dimension_pos : 1 ≤ d
  vectors : Finset (Fin d → ℕ)
  binary_vectors : Finset (Fin d → List ℕ)
  binary_vectors_spec : binary_vectors = vectors.image binaryVector
  automaton : NFA (Symbol × {v // v ∈ vectors}) Q
  initial : Q
  start_eq : automaton.start = {initial}
  constraint : Set (Fin d → ℕ)
  semilinear : Cslib.Language.IsSemilinear constraint
  presentation : List ((Fin d → ℕ) × List (Fin d → ℕ))
  binary_presentation : List (List (Fin d → List ℕ))
  binary_presentation_spec : binary_presentation =
    presentation.map (fun p => (p.1 :: p.2).map binaryVector)
  presentation_spec : ∀ v, v ∈ constraint ↔
    ∃ p ∈ presentation, ∃ c : List ℕ,
      c.length = p.2.length ∧ v = p.1 + Cslib.Language.linComb p.2 c

/-- Determinism is uniqueness of the successor/vector pair for a state and
input letter, without fixing the vector in advance. -/
def PA.IsDeterministic {Symbol Q : Type*} [Fintype Symbol] [Fintype Q] {d : ℕ}
    (A : PA Symbol Q d) : Prop :=
  ∀ (q : Q) (a : Symbol) (q₁ q₂ : Q) (v₁ v₂ : {v // v ∈ A.vectors}),
    q₁ ∈ A.automaton.step q (a, v₁) →
    q₂ ∈ A.automaton.step q (a, v₂) → q₁ = q₂ ∧ v₁ = v₂

/-- An infinite run reading the input letters of `w` and projecting away the
vector component of each transition label. -/
structure Run {Symbol Q : Type*} [Fintype Symbol] [Fintype Q] {d : ℕ}
    (A : PA Symbol Q d) (w : ℕ → Symbol) where
  state : ℕ → Q
  vector : ℕ → {v // v ∈ A.vectors}
  initial : state 0 = A.initial
  step : ∀ n, state (n + 1) ∈ A.automaton.step (state n) (w n, vector n)

/-- The sum of the first `n` transition vectors; the empty prefix has sum zero. -/
def Run.prefixSum {Symbol Q : Type*} [Fintype Symbol] [Fintype Q] {d : ℕ}
    {A : PA Symbol Q d} {w : ℕ → Symbol} (r : Run A w) (n : ℕ) : Fin d → ℕ :=
  ∑ i ∈ Finset.range n, (r.vector i).val

/-- The six acceptance conditions: SPA, sRPA, aRPA, sBPA, aBPA and CPA. -/
inductive Acceptance where
  | safety
  | synchronousReachability
  | asynchronousReachability
  | synchronousBuchi
  | asynchronousBuchi
  | coBuchi

/-- Acceptance of one shared infinite run. Asynchronous conditions permit
independent positions on that run; co-Büchi uses the strict tail `n > n₀`. -/
def Run.Accepting {Symbol Q : Type*} [Fintype Symbol] [Fintype Q] {d : ℕ}
    {A : PA Symbol Q d} {w : ℕ → Symbol} (r : Run A w) : Acceptance → Prop
  | .safety =>
      ∀ n, r.prefixSum n ∈ A.constraint ∧ r.state n ∈ A.automaton.accept
  | .synchronousReachability =>
      ∃ n, r.prefixSum n ∈ A.constraint ∧ r.state n ∈ A.automaton.accept
  | .asynchronousReachability =>
      (∃ n, r.prefixSum n ∈ A.constraint) ∧
        (∃ n, r.state n ∈ A.automaton.accept)
  | .synchronousBuchi =>
      {n | r.prefixSum n ∈ A.constraint ∧ r.state n ∈ A.automaton.accept}.Infinite
  | .asynchronousBuchi =>
      {n | r.prefixSum n ∈ A.constraint}.Infinite ∧
        {n | r.state n ∈ A.automaton.accept}.Infinite
  | .coBuchi =>
      ∃ n₀, ∀ n, n₀ < n →
        r.prefixSum n ∈ A.constraint ∧ r.state n ∈ A.automaton.accept

/-- **Parikh automata over infinite words.** The language for each acceptance
condition consists exactly of the infinite words admitting an accepting run.
Safety requires both constraint membership and an accepting state at every
position, including zero. Synchronous reachability requires both at one position;
asynchronous reachability permits separate positions on the same run.
Synchronous Büchi requires infinitely many joint positions; asynchronous Büchi
requires infinitely many positions for each condition separately on the same
run. Co-Büchi requires both at every position strictly after some cutoff.
Even reachability requires a legal run on the entire infinite word.

`PA` records a finite alphabet, finite states, positive dimension, a finite
vector alphabet, a unique initial state, and the existing semilinearity predicate
with a finite base/period-list presentation. `PA.binary_vectors_spec` and
`PA.binary_presentation_spec` require the supplied binary inputs to encode
the transition vectors and each base/period list using `binaryVector`.
`PA.IsDeterministic` expresses uniqueness of the successor
and vector together for each state and input letter.

Source: S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over
Infinite Words", FSTTCS 2022, LIPIcs 250, article 40,
doi:10.4230/LIPIcs.FSTTCS.2022.40; arXiv:2207.07694v3, Sections 2 and 3. -/
public def_wanted parikh_language {Symbol Q : Type*} [Fintype Symbol] [Fintype Q]
    {d : ℕ} (A : PA Symbol Q d) (condition : Acceptance) :
    {L : Set (ℕ → Symbol) // ∀ w, w ∈ L ↔ ∃ r : Run A w, r.Accepting condition}

end Cslib.ParikhAutomataInfiniteWordsWanted
