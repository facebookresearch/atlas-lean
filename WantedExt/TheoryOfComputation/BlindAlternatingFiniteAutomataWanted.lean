/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.Language

@[expose] public section

namespace Cslib.BlindAlternatingFiniteAutomataWanted

/-- **Blind alternating finite automaton.** A BAFA with `n` universal states, `k` input
symbols and `l` certificate symbols: a transition relation `step` sending a state, an input
symbol or end-marker and a certificate symbol or blank to a set of pairs of a next state
and a certificate-head move in `{0, 1}`, an initial state `start` and a set `accept` of
accepting states. The two end-markers are `Sum.inr 0` and `Sum.inr 1`; the certificate
blank is `none`. -/
structure BAFA (n k l : ℕ) where
  step : Fin n → (Fin k ⊕ Fin 2) → Option (Fin l) → Set (Fin n × Fin 2)
  start : Fin n
  accept : Set (Fin n)

/-- **End-marked input.** The input word between its left and right end-markers. -/
def markedInput {k : ℕ} (w : List (Fin k)) : List (Fin k ⊕ Fin 2) :=
  [Sum.inr 0] ++ w.map Sum.inl ++ [Sum.inr 1]

/-- **Universal acceptance of a BAFA from a state.** Acceptance of the rest of the
marked input from a state and a branch's certificate-head position, on a fixed
certificate tape. Every transition consumes one input symbol, including the right
end-marker, and moves the certificate head by its move. A stuck branch rejects; the
final state is checked after the marked input. -/
def acceptsFrom {n k l : ℕ} (B : BAFA n k l) (tape : ℕ → Option (Fin l)) :
    List (Fin k ⊕ Fin 2) → Fin n → ℕ → Prop
  | [], u, _ => u ∈ B.accept
  | σ :: rest, u, p =>
      (B.step u σ (tape p)).Nonempty ∧
        ∀ next ∈ B.step u σ (tape p),
          acceptsFrom B tape rest next.1 (p + next.2.val)

/-- **BAFA acceptance with a certificate.** The automaton accepts the input with a
single finite certificate shared by all universal branches, starting in its initial
state with the certificate head on the first cell; lookup beyond the certificate's
length supplies the infinite blank tail. -/
def AcceptsWithCertificate {n k l : ℕ} (B : BAFA n k l)
    (w : List (Fin k)) (c : List (Fin l)) : Prop :=
  acceptsFrom B (fun p => c[p]?) (markedInput w) B.start 0

/-- **Language of a BAFA.** The words that the automaton accepts with some finite
certificate. -/
def language {n k l : ℕ} (B : BAFA n k l) : Language (Fin k) :=
  {w | ∃ c : List (Fin l), AcceptsWithCertificate B w c}

/-- **Emptiness of a BAFA.** The language of the automaton is empty: no input is
accepted with any certificate. -/
def IsEmpty {n k l : ℕ} (B : BAFA n k l) : Prop :=
  language B = 0

/-- **Realtime private alternating finite automaton.** A PAFA with `n` universal
states, `m` existential states and `k` input symbols: a universal transition relation
`stepU` sending a universal state, the current existential state and an input symbol or
end-marker to a set of pairs of a next universal state and a communication; an existential
relation `stepE` giving the legal existential successors of a handed-over existential
state; an initial universal state `startU`, an initial existential state `startE` and a set
`accept` of accepting universal states. A universal successor carrying `none` makes no
communication; `some e` hands state `e` to the existential player. The two end-markers are
`Sum.inr 0` and `Sum.inr 1`. -/
structure PAFA (n m k : ℕ) where
  stepU : Fin n → Fin m → (Fin k ⊕ Fin 2) → Set (Fin n × Option (Fin m))
  stepE : Fin m → Set (Fin m)
  startU : Fin n
  startE : Fin m
  accept : Set (Fin n)

/-- **Blind PAFA.** The universal player only ever communicates the fixed initial
existential state, so the existential player observes only the communication count. -/
def PAFA.IsBlind {n m k : ℕ} (P : PAFA n m k) : Prop :=
  ∀ (u : Fin n) (e : Fin m) (σ : Fin k ⊕ Fin 2)
    (u' : Fin n) (request : Fin m),
    (u', some request) ∈ P.stepU u e σ → request = P.startE

/-- **Strategy acceptance of a PAFA from a configuration.** Acceptance after pruning
existential choices by one shared strategy.
The strategy sees only the number of previous communications and the state
handed over. No communication preserves both the current existential state
and that count. A communication selects a legal existential successor and
increments the count. Each universal step consumes one input symbol, and
stuck universal or existential branches reject. -/
def PAFA.acceptsFrom {n m k : ℕ} (P : PAFA n m k)
    (s : ℕ → Fin m → Fin m) :
    List (Fin k ⊕ Fin 2) → Fin n → Fin m → ℕ → Prop
  | [], u, _, _ => u ∈ P.accept
  | σ :: rest, u, e, t =>
      (P.stepU u e σ).Nonempty ∧
        ∀ next ∈ P.stepU u e σ,
          match next.2 with
          | none => P.acceptsFrom s rest next.1 e t
          | some request =>
              s t request ∈ P.stepE request ∧
                P.acceptsFrom s rest next.1 (s t request) (t + 1)

/-- **PAFA acceptance with a strategy.** Acceptance of the marked input under a
strategy from the initial configuration `(startU, startE)` with no previous
communications. Existential transitions occur on communication after a
universal input step; there is no initial existential transition. -/
def PAFA.AcceptsWithStrategy {n m k : ℕ} (P : PAFA n m k)
    (w : List (Fin k)) (s : ℕ → Fin m → Fin m) : Prop :=
  P.acceptsFrom s (markedInput w) P.startU P.startE 0

/-- **Language of a PAFA.** The private alternating language: the words accepted
with one strategy shared by all branches, whose responses must be legal at every
communication reached in the run. -/
def PAFA.language {n m k : ℕ} (P : PAFA n m k) : Language (Fin k) :=
  {w | ∃ s : ℕ → Fin m → Fin m, P.AcceptsWithStrategy w s}

/-- **BAFAs are the blind private alternating automata.** Certificate BAFAs and
realtime private alternating finite automata whose
universal part only hands over one fixed existential state recognize exactly
the same languages: every certificate BAFA has a blind PAFA recognizing its
language, and every blind PAFA has a certificate BAFA recognizing its language.
The input alphabet is unchanged; state and certificate alphabet sizes may
change. Finite sets are represented by `Fin`, and initial states ensure both
state sets are nonempty. Acceptance requires consuming the right end-marker;
stuck branches reject. In a blind PAFA the shared strategy is a sequence of
legal existential choices indexed only by communication count. Only finitely
many choices are used on any finite realtime input.

Source: H. Gökalp Demirci, M. Hirvensalo, K. Reinhardt, A. C. Cem Say and
A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating
realtime automata", Logical Methods in Computer Science 15(3), paper 22 (2019),
Section 3, the two definitions of BAFAs (arXiv:1407.0334v5 numbering),
doi:10.23638/LMCS-15(3:22)2019. -/
theorem_wanted blind_alternating_private_iff (k : ℕ) :
    (∀ (n l : ℕ) (B : BAFA n k l),
      ∃ (n' m : ℕ) (P : PAFA n' m k), P.IsBlind ∧ P.language = language B) ∧
    (∀ (n m : ℕ) (P : PAFA n m k), P.IsBlind →
      ∃ (n' l : ℕ) (B : BAFA n' k l), language B = P.language)

end Cslib.BlindAlternatingFiniteAutomataWanted
