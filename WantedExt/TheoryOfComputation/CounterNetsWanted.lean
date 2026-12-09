/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.DFA

/-!
# Counter nets

A `k`-dimensional counter net is a nondeterministic finite automaton with `k`
counters over the natural numbers, where every transition changes the counters
by a fixed integer vector and there are no zero tests; a word is accepted when
some run from the zero vector reaches an accepting state without a counter
going negative.

The model (`CounterNet`, with deterministic nets, runs, accepting runs and the
accepted language) is defined transparently below. The correspondence for the
zero-dimensional case, that `0`-counter nets accept exactly the regular
languages, is stated as a `theorem_wanted`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CounterNetsWanted

/-- A `k`-dimensional counter net (`k`-CN): a tuple `𝒜 = (Σ, Q, Q₀, δ, F)`
with a finite alphabet `Σ`, a finite set `Q` of states, initial states
`Q₀ ⊆ Q`, accepting states `F ⊆ Q` and a finite set of transitions
`δ ⊆ Q × Σ × ℤ^k × Q`. The vector `𝐞` of a transition `(p, σ, 𝐞, q)`
is its *effect*. -/
structure CounterNet (α : Type*) (Q : Type*) (k : ℕ) [Finite α] [Finite Q] where
  /-- The set `Q₀` of initial states. -/
  init : Finset Q
  /-- The set `F` of accepting states. -/
  final : Finset Q
  /-- The finite transition set `δ ⊆ Q × Σ × ℤ^k × Q`. -/
  trans : Finset (Q × α × (Fin k → ℤ) × Q)

namespace CounterNet

/-- `vecDiff 𝐯' 𝐯` is the effect `𝐯' - 𝐯` of a step from `𝐯` to `𝐯'`: the coordinate-wise
difference of the two counter vectors, as integers. -/
def vecDiff {k : ℕ} (v u : Fin k → ℕ) : Fin k → ℤ :=
  fun j => (v j : ℤ) - (u j : ℤ)

/-- A counter net is *deterministic* (`k`-DCN) when `|Q₀| = 1` and each pair
`(p, σ)` has at most one transition. -/
def IsDeterministic {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Prop :=
  A.init.card = 1 ∧
    ∀ (p : Q) (σ : α) (e₁ : Fin k → ℤ) (q₁ : Q) (e₂ : Fin k → ℤ) (q₂ : Q),
      (p, σ, e₁, q₁) ∈ A.trans → (p, σ, e₂, q₂) ∈ A.trans → (e₁, q₁) = (e₂, q₂)

/-- A *run* of a counter net on a word: a sequence of configurations
`(q, 𝐯) ∈ Q × ℕ^k`, one more than the number of letters, where each step
`(qᵢ₋₁, σᵢ, 𝐯ᵢ - 𝐯ᵢ₋₁, qᵢ)` is a transition. Since every vector lies in
`ℕ^k`, a transition can be taken only if no counter becomes negative. -/
inductive IsRun {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : List α → List (Q × (Fin k → ℕ)) → Prop
  | single (c : Q × (Fin k → ℕ)) : IsRun A [] [c]
  | step {w : List α} {cfgs : List (Q × (Fin k → ℕ))} {p q : Q} {u v : Fin k → ℕ}
      {σ : α} (hδ : (p, σ, vecDiff v u, q) ∈ A.trans)
      (h : IsRun A w ((q, v) :: cfgs)) : IsRun A (σ :: w) ((p, u) :: (q, v) :: cfgs)

/-- A run is *accepting* when it starts in an initial state with all counters
zero and ends in an accepting state. -/
def IsAccepting {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) (w : List α) (cfgs : List (Q × (Fin k → ℕ))) : Prop :=
  A.IsRun w cfgs ∧
    (∃ (q₀ : Q) (v₀ : Fin k → ℕ),
      cfgs.head? = some (q₀, v₀) ∧ q₀ ∈ A.init ∧ v₀ = 0) ∧
    (∃ (qₙ : Q) (vₙ : Fin k → ℕ),
      cfgs.getLast? = some (qₙ, vₙ) ∧ qₙ ∈ A.final)

/-- The *language* `L(𝒜) ⊆ Σ*` of a counter net: the set of words with an
accepting run. -/
def language {α : Type*} {Q : Type*} {k : ℕ} [Finite α] [Finite Q]
    (A : CounterNet α Q k) : Language α :=
  {w | ∃ cfgs, A.IsAccepting w cfgs}

end CounterNet

/-- **Zero-dimensional counter nets accept exactly the regular languages.** A
`0`-dimensional counter net is a nondeterministic finite automaton, so a
language over a finite alphabet is accepted by some `0`-counter net (over finite
states) if and only if it is regular.

Source: Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun,
"Dimension-Minimality and Primality of Counter Nets", in *Foundations of
Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in
Computer Science, Springer, 2024, pp. 229–249,
https://doi.org/10.1007/978-3-031-57231-9_11; read in arXiv:2307.14492v2:
Section 1 and Remark 1 (the result), Section 2 (counter nets, runs and languages). -/
public theorem_wanted isRegular_iff_exists_zeroCN_language {α : Type*} [Finite α]
    (L : Language α) :
    L.IsRegular ↔
      ∃ (Q : Type*) (hQ : Finite Q) (A : CounterNet α Q 0), A.language = L

end Cslib.CounterNetsWanted
