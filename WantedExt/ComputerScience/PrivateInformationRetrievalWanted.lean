/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi

/-!
# Private information retrieval schemes

B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan, *Private Information Retrieval*,
Journal of the ACM, 1998.

A database is `Fin n → β`; take `β = Bool` for binary databases and `S = Fin k` for
exactly `k` servers. Every server receives the same database. Coins have an arbitrary
PMF, and correctness includes even coin values of probability zero. Privacy concerns
only visible queries, excluding the client's retained state. Statistical privacy is
given both for single servers and for coalitions of size at most `t`.

The communication formulas use finite, nonempty query and answer alphabets, so that
`Nat.clog 2` is the length of a fixed binary encoding. The uniform and indexed models
have separate scheme data; the embedding uses constant alphabet families.
-/

@[expose] public section

namespace Cslib.Crypto.PrivateInformationRetrieval

open scoped BigOperators NNReal

/-- A one-round scheme with per-server alphabets, coin type `R`, and retained-state type `C`.
The query algorithm has no database argument and runs before any answers are received. -/
structure IndexedScheme (n : ℕ) (β S : Type*) (Q A : S → Type*) (R C : Type*) where
  coins : PMF R
  query : Fin n → R → ((s : S) → Q s) × C
  answer : (s : S) → (Fin n → β) → Q s → A s
  reconstruct : C → ((s : S) → A s) → β

/-- A one-round scheme with one query alphabet `Q` and one answer alphabet `A`. -/
structure UniformScheme (n : ℕ) (β S Q A R C : Type*) where
  coins : PMF R
  query : Fin n → R → (S → Q) × C
  answer : S → (Fin n → β) → Q → A
  reconstruct : C → (S → A) → β

namespace IndexedScheme

/-- Reconstruction returns the requested entry for every database, index, and coin value. -/
def PerfectlyCorrect {n : ℕ} {β S R C : Type*} {Q A : S → Type*}
    (p : IndexedScheme n β S Q A R C) : Prop :=
  ∀ (x : Fin n → β) (i : Fin n) (r : R),
    p.reconstruct (p.query i r).2 (fun s => p.answer s x ((p.query i r).1 s)) = x i

/-- The marginal law of the query visible to server `s`. -/
noncomputable def queryLaw {n : ℕ} {β S R C : Type*} {Q A : S → Type*}
    (p : IndexedScheme n β S Q A R C) (s : S) (i : Fin n) : PMF (Q s) :=
  p.coins.map fun r => (p.query i r).1 s

/-- Each server's query law is independent of the requested index. -/
def PerfectlyPrivate {n : ℕ} {β S R C : Type*} {Q A : S → Type*}
    (p : IndexedScheme n β S Q A R C) : Prop :=
  ∀ (s : S) (i j : Fin n), p.queryLaw s i = p.queryLaw s j

/-- The joint law of the queries visible to a coalition, preserving their correlations. -/
noncomputable def coalitionLaw {n : ℕ} {β S R C : Type*} [DecidableEq S]
    {Q A : S → Type*} (p : IndexedScheme n β S Q A R C)
    (T : Finset S) (i : Fin n) : PMF ((s : T) → Q s) :=
  p.coins.map fun r s => (p.query i r).1 s

/-- The joint law of a query tuple; server selections may repeat. -/
noncomputable def tupleLaw {n t : ℕ} {β S R C : Type*} {Q A : S → Type*}
    (p : IndexedScheme n β S Q A R C) (f : Fin t → S) (i : Fin n) :
    PMF ((m : Fin t) → Q (f m)) :=
  p.coins.map fun r m => (p.query i r).1 (f m)

/-- Every coalition of at most `t` servers has an index-independent joint query law. -/
def TPrivate {n : ℕ} {β S R C : Type*} [DecidableEq S] {Q A : S → Type*}
    (p : IndexedScheme n β S Q A R C) (t : ℕ) : Prop :=
  ∀ (T : Finset S), T.card ≤ t →
    ∀ (i j : Fin n), p.coalitionLaw T i = p.coalitionLaw T j

/-- Single-server query laws are within statistical distance `δ` for any two indices. -/
def StatisticallyPrivate {n : ℕ} {β S R C : Type*} {Q A : S → Type*}
    [∀ s, Fintype (Q s)] (p : IndexedScheme n β S Q A R C) (δ : ℝ≥0) : Prop :=
  ∀ (s : S) (i j : Fin n),
    Cslib.Probability.PMF.StatisticallyClose (p.queryLaw s i) (p.queryLaw s j) δ

/-- Joint query laws for coalitions of at most `t` servers are within distance `δ`. -/
def StatisticallyTPrivate {n : ℕ} {β S R C : Type*} [DecidableEq S]
    {Q A : S → Type*} [∀ s, Fintype (Q s)]
    (p : IndexedScheme n β S Q A R C) (t : ℕ) (δ : ℝ≥0) : Prop :=
  ∀ (T : Finset S), T.card ≤ t → ∀ (i j : Fin n),
    Cslib.Probability.PMF.StatisticallyClose (p.coalitionLaw T i) (p.coalitionLaw T j) δ

end IndexedScheme

namespace UniformScheme

/-- Reconstruction returns the requested entry for every database, index, and coin value. -/
def PerfectlyCorrect {n : ℕ} {β S Q A R C : Type*}
    (p : UniformScheme n β S Q A R C) : Prop :=
  ∀ (x : Fin n → β) (i : Fin n) (r : R),
    p.reconstruct (p.query i r).2 (fun s => p.answer s x ((p.query i r).1 s)) = x i

/-- The marginal law of the query visible to server `s`. -/
noncomputable def queryLaw {n : ℕ} {β S Q A R C : Type*}
    (p : UniformScheme n β S Q A R C) (s : S) (i : Fin n) : PMF Q :=
  p.coins.map fun r => (p.query i r).1 s

/-- Each server's query law is independent of the requested index. -/
def PerfectlyPrivate {n : ℕ} {β S Q A R C : Type*}
    (p : UniformScheme n β S Q A R C) : Prop :=
  ∀ (s : S) (i j : Fin n), p.queryLaw s i = p.queryLaw s j

/-- The joint law of the queries visible to a coalition, preserving their correlations. -/
noncomputable def coalitionLaw {n : ℕ} {β S Q A R C : Type*} [DecidableEq S]
    (p : UniformScheme n β S Q A R C) (T : Finset S) (i : Fin n) : PMF (T → Q) :=
  p.coins.map fun r s => (p.query i r).1 s

/-- Every coalition of at most `t` servers has an index-independent joint query law. -/
def TPrivate {n : ℕ} {β S Q A R C : Type*} [DecidableEq S]
    (p : UniformScheme n β S Q A R C) (t : ℕ) : Prop :=
  ∀ (T : Finset S), T.card ≤ t →
    ∀ (i j : Fin n), p.coalitionLaw T i = p.coalitionLaw T j

/-- Single-server query laws are within statistical distance `δ` for any two indices. -/
def StatisticallyPrivate {n : ℕ} {β S Q A R C : Type*} [Fintype Q]
    (p : UniformScheme n β S Q A R C) (δ : ℝ≥0) : Prop :=
  ∀ (s : S) (i j : Fin n),
    Cslib.Probability.PMF.StatisticallyClose (p.queryLaw s i) (p.queryLaw s j) δ

/-- Joint query laws for coalitions of at most `t` servers are within distance `δ`. -/
def StatisticallyTPrivate {n : ℕ} {β S Q A R C : Type*} [DecidableEq S] [Fintype Q]
    (p : UniformScheme n β S Q A R C) (t : ℕ) (δ : ℝ≥0) : Prop :=
  ∀ (T : Finset S), T.card ≤ t → ∀ (i j : Fin n),
    Cslib.Probability.PMF.StatisticallyClose (p.coalitionLaw T i) (p.coalitionLaw T j) δ

/-- Embed a uniform scheme using its alphabets at every server, retaining all algorithms. -/
def toIndexed {n : ℕ} {β S Q A R C : Type*}
    (p : UniformScheme n β S Q A R C) :
    IndexedScheme n β S (fun _ => Q) (fun _ => A) R C where
  coins := p.coins
  query := p.query
  answer := p.answer
  reconstruct := p.reconstruct

end UniformScheme

/-- Fixed-length query and answer communication for finite, nonempty indexed alphabets. -/
def indexedCommunication (S : Type*) [Fintype S] (Q A : S → Type*)
    [∀ s, Fintype (Q s)] [∀ s, Nonempty (Q s)]
    [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] : ℕ :=
  ∑ s, (Nat.clog 2 (Fintype.card (Q s)) + Nat.clog 2 (Fintype.card (A s)))

/-- Fixed-length communication for finite, nonempty uniform alphabets. -/
def uniformCommunication (S Q A : Type*) [Fintype S]
    [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A] : ℕ :=
  Fintype.card S * (Nat.clog 2 (Fintype.card Q) + Nat.clog 2 (Fintype.card A))

/-- Communication of an indexed scheme with fixed-length binary encodings. -/
def IndexedScheme.communication {n : ℕ} {β S R C : Type*} [Fintype S]
    {Q A : S → Type*} [∀ s, Fintype (Q s)] [∀ s, Nonempty (Q s)]
    [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
    (_p : IndexedScheme n β S Q A R C) : ℕ :=
  indexedCommunication S Q A

/-- Communication of a uniform scheme with fixed-length binary encodings. -/
def UniformScheme.communication {n : ℕ} {β S Q A R C : Type*} [Fintype S]
    [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (_p : UniformScheme n β S Q A R C) : ℕ :=
  uniformCommunication S Q A

/-- **Coalition privacy and the indexed model of private information retrieval, as a statement.**
Perfect `t`-privacy is equivalent to
index independence of the joint law of every `t`-tuple of queries, allowing repeated
servers. Ordinary perfect privacy is exactly `1`-privacy. Every uniform one-round
scheme embeds into the indexed model with unchanged coins, queries and retained state,
deterministic answers, reconstruction, correctness, perfect and statistical privacy
(including every coalition threshold), and communication.

Databases are replicated: every answer function receives the same `x : Fin n → β`.
Perfect correctness and the privacy refinements are the predicates above. The statistical
parameter is nonnegative, and alphabets used for communication are finite and nonempty.

The model follows Chor, Goldreich, Kushilevitz and Sudan, Definition 1 and Section 2.2,
which use a binary database, uniform coins and `t`-privacy for tuples of servers with
`t < k`, where `k` is the number of servers.

Source: B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan,
*Private Information Retrieval*, Journal of the ACM, 1998. -/
theorem_wanted privateInformationRetrieval {n : ℕ} {β S R C Q A : Type*}
    [Fintype S] [DecidableEq S] [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    {Qs As : S → Type*} (p : IndexedScheme n β S Qs As R C)
    (u : UniformScheme n β S Q A R C) :
    (∀ t, p.TPrivate t ↔ ∀ (f : Fin t → S) (i j : Fin n),
      p.tupleLaw f i = p.tupleLaw f j) ∧
    (p.TPrivate 1 ↔ p.PerfectlyPrivate) ∧
    u.toIndexed.coins = u.coins ∧
    u.toIndexed.query = u.query ∧
    u.toIndexed.answer = u.answer ∧
    u.toIndexed.reconstruct = u.reconstruct ∧
    (u.toIndexed.PerfectlyCorrect ↔ u.PerfectlyCorrect) ∧
    (u.toIndexed.PerfectlyPrivate ↔ u.PerfectlyPrivate) ∧
    (∀ t, u.toIndexed.TPrivate t ↔ u.TPrivate t) ∧
    (∀ δ, u.toIndexed.StatisticallyPrivate δ ↔ u.StatisticallyPrivate δ) ∧
    (∀ t δ, u.toIndexed.StatisticallyTPrivate t δ ↔ u.StatisticallyTPrivate t δ) ∧
    u.toIndexed.communication = u.communication

end Cslib.Crypto.PrivateInformationRetrieval

end
