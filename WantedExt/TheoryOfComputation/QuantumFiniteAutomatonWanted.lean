/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace TheoryOfComputation.QuantumFiniteAutomatonWanted

open scoped BigOperators ComplexOrder

/-- The disjoint summand supplies the left (`false`) and right (`true`) end-markers. -/
def markedInput (Alphabet : Type*) (w : List Alphabet) : List (Alphabet ⊕ Bool) :=
  Sum.inr false :: (w.map Sum.inl ++ [Sum.inr true])

/-- Finite register, Kraus operators, and final two-outcome projective measurement. -/
structure RealtimeQFA (Alphabet Q : Type*) [Fintype Alphabet] [Fintype Q] [DecidableEq Q] where
  initialBasis : Q
  krausCount : Alphabet ⊕ Bool → ℕ
  kraus : (σ : Alphabet ⊕ Bool) → Fin (krausCount σ) → Matrix Q Q ℂ
  kraus_complete : ∀ σ, ∑ k, (kraus σ k).conjTranspose * kraus σ k = 1
  accepting : Matrix Q Q ℂ
  rejecting : Matrix Q Q ℂ
  accepting_hermitian : accepting.IsHermitian
  rejecting_hermitian : rejecting.IsHermitian
  accepting_idempotent : accepting * accepting = accepting
  rejecting_idempotent : rejecting * rejecting = rejecting
  measurement_orthogonal : accepting * rejecting = 0
  measurement_complete : accepting + rejecting = 1

/-- Density evolution and exact acceptance semantics for a realtime QFA. -/
structure RealtimeQFASemantics {Alphabet Q : Type*} [Fintype Alphabet] [Fintype Q] [DecidableEq Q]
    (M : RealtimeQFA Alphabet Q) where
  density : List (Alphabet ⊕ Bool) → Matrix Q Q ℂ
  density_initial : density [] = Matrix.single M.initialBasis M.initialBasis 1
  density_step : ∀ (xs : List (Alphabet ⊕ Bool)) (σ : Alphabet ⊕ Bool),
    density (xs ++ [σ]) =
      ∑ k, M.kraus σ k * density xs * (M.kraus σ k).conjTranspose
  density_positive : ∀ xs, (density xs).PosSemidef
  density_trace : ∀ xs, (density xs).trace = 1
  acceptanceProbability : List Alphabet → ℝ
  acceptance_eq : ∀ w, (acceptanceProbability w : ℂ) =
    (M.accepting * density (markedInput Alphabet w)).trace
  acceptance_bounds : ∀ w, 0 ≤ acceptanceProbability w ∧ acceptanceProbability w ≤ 1
  nondeterministicLanguage : Set (List Alphabet)
  nondeterministic_eq : nondeterministicLanguage = {w | 0 < acceptanceProbability w}
  universalLanguage : Set (List Alphabet)
  universal_eq : universalLanguage = {w | acceptanceProbability w = 1}

/-- **Realtime quantum finite automata.** For every finite input alphabet and finite
register with a distinguished initial basis state, Kraus completeness and a complete
two-outcome projective measurement determine density evolution and acceptance semantics.
The initial density is the basis-state outer product; each symbol acts in input order.
Both end-markers are processed, and acceptance is measured only after the right marker.
Nondeterministic acceptance means positive probability; universal acceptance means
probability one. Density positivity, trace one, and probability bounds express the
standard density-matrix and probability conditions.

Source: H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and
Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime
automata", Logical Methods in Computer Science 15(3), 2019, paper 22,
doi:10.23638/LMCS-15(3:22)2019; arXiv:1407.0334v5, Section 4. -/
def_wanted quantum_finite_automaton_semantics {Alphabet Q : Type*}
    [Fintype Alphabet] [Fintype Q] [DecidableEq Q] (M : RealtimeQFA Alphabet Q) :
    RealtimeQFASemantics M

end TheoryOfComputation.QuantumFiniteAutomatonWanted
