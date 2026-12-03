/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.DeriveFintype

/-!
# Alternating quantum finite automata

The conventions are those of Section 4 of Demirci, Hirvensalo, Reinhardt, Say and
Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime
automata", Logical Methods in Computer Science 15(3), 2019, paper 22,
doi:10.23638/LMCS-15(3:22)2019, arXiv:1407.0334v5.
-/

namespace AlternatingQuantumFiniteAutomata

public section

inductive InputSymbol (α : Type*)
  | letter : α → InputSymbol α
  | leftMarker
  | rightMarker
  deriving Fintype

def markedInput {α : Type*} (w : List α) : List (InputSymbol α) :=
  .leftMarker :: w.map .letter ++ [.rightMarker]

abbrev QuantumVector (n : ℕ) := EuclideanSpace ℂ (Fin n)

abbrev PureState (n : ℕ) := {ψ : QuantumVector n // ‖ψ‖ = 1}

noncomputable def basisState {n : ℕ} (q : Fin n) : PureState n :=
  ⟨EuclideanSpace.single q 1, by simp⟩

noncomputable def normalize {n : ℕ} (v : QuantumVector n)
    (h : ‖v‖ ≠ 0) : PureState n :=
  ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ h]⟩

structure Superoperator (n : ℕ) where
  outcomeCount : ℕ
  operation : Fin outcomeCount → Matrix (Fin n) (Fin n) ℂ
  complete : ∑ k, (operation k).conjTranspose * operation k = 1

noncomputable def Superoperator.apply {n : ℕ} (E : Superoperator n)
    (k : Fin E.outcomeCount) (ψ : PureState n) : QuantumVector n :=
  WithLp.toLp 2 ((E.operation k).mulVec (WithLp.ofLp ψ.val))

noncomputable def Superoperator.probability {n : ℕ} (E : Superoperator n)
    (ψ : PureState n) (k : Fin E.outcomeCount) : ℝ :=
  ‖E.apply k ψ‖ ^ 2

abbrev Superoperator.Enabled {n : ℕ} (E : Superoperator n) (ψ : PureState n) :=
  {k : Fin E.outcomeCount // E.probability ψ k ≠ 0}

noncomputable def Superoperator.branch {n : ℕ} (E : Superoperator n)
    (ψ : PureState n) (k : E.Enabled ψ) : PureState n :=
  normalize (E.apply k.val ψ) (by
    intro h
    apply k.property
    simp [Superoperator.probability, h])

noncomputable def Superoperator.evolve {n : ℕ} (E : Superoperator n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ k, E.operation k * ρ * (E.operation k).conjTranspose

structure FinalMeasurement (n : ℕ) where
  accept : Matrix (Fin n) (Fin n) ℂ
  reject : Matrix (Fin n) (Fin n) ℂ
  accept_selfAdjoint : accept.conjTranspose = accept
  reject_selfAdjoint : reject.conjTranspose = reject
  accept_idempotent : accept * accept = accept
  reject_idempotent : reject * reject = reject
  orthogonal : accept * reject = 0
  exhaustive : accept + reject = 1

structure QFA (α : Type*) [Fintype α] where
  dimension : ℕ
  initial : Fin dimension
  channel : InputSymbol α → Superoperator dimension
  measurement : FinalMeasurement dimension

noncomputable def QFA.initialDensity {α : Type*} [Fintype α] (M : QFA α) :
    Matrix (Fin M.dimension) (Fin M.dimension) ℂ :=
  let ψ := WithLp.ofLp (basisState M.initial).val
  fun i j => ψ i * star (ψ j)

noncomputable def QFA.finalDensity {α : Type*} [Fintype α] (M : QFA α)
    (w : List α) : Matrix (Fin M.dimension) (Fin M.dimension) ℂ :=
  (markedInput w).foldl (fun ρ σ => (M.channel σ).evolve ρ) M.initialDensity

noncomputable def QFA.acceptanceProbability {α : Type*} [Fintype α] (M : QFA α)
    (w : List α) : ℝ :=
  (Matrix.trace (M.measurement.accept * M.finalDensity w)).re

def QFA.nondeterministicLanguage {α : Type*} [Fintype α] (M : QFA α) :
    Set (List α) :=
  {w | 0 < M.acceptanceProbability w}

def QFA.universalLanguage {α : Type*} [Fintype α] (M : QFA α) : Set (List α) :=
  {w | M.acceptanceProbability w = 1}

inductive StateKind
  | existential
  | universal

structure AQFA (α : Type*) [Fintype α] where
  classicalCount : ℕ
  kind : Fin classicalCount → StateKind
  initialClassical : Fin classicalCount
  accepting : Set (Fin classicalCount)
  dimension : ℕ
  initialQuantum : Fin dimension
  channel : InputSymbol α → Fin classicalCount → Superoperator dimension
  successor : (σ : InputSymbol α) → (c : Fin classicalCount) →
    Fin (channel σ c).outcomeCount → Fin classicalCount
  advance : (σ : InputSymbol α) → (c : Fin classicalCount) →
    Fin (channel σ c).outcomeCount → Bool
  atMostTwoSteps : ∀ (σ : InputSymbol α) (c : Fin classicalCount)
    (ψ : PureState dimension) (k : (channel σ c).Enabled ψ),
    advance σ c k.val = false →
    ∀ l : (channel σ (successor σ c k.val)).Enabled ((channel σ c).branch ψ k),
      advance σ (successor σ c k.val) l.val = true

abbrev ExistentialAQFA (α : Type*) [Fintype α] :=
  {M : AQFA α // ∀ c, M.kind c = .existential}

abbrev UniversalAQFA (α : Type*) [Fintype α] :=
  {M : AQFA α // ∀ c, M.kind c = .universal}

inductive ComputationTree {α : Type*} [Fintype α] (M : AQFA α)
  | leaf (classical : Fin M.classicalCount) (quantum : PureState M.dimension)
  | node (symbol : InputSymbol α) (classical : Fin M.classicalCount)
      (quantum : PureState M.dimension)
      (children : (M.channel symbol classical).Enabled quantum → ComputationTree M)

inductive IsComputation {α : Type*} [Fintype α] (M : AQFA α) :
    List (InputSymbol α) → Fin M.classicalCount → PureState M.dimension →
      ComputationTree M → Prop
  | finished (c : Fin M.classicalCount) (ψ : PureState M.dimension) :
      IsComputation M [] c ψ (.leaf c ψ)
  | step (σ : InputSymbol α) (rest : List (InputSymbol α))
      (c : Fin M.classicalCount) (ψ : PureState M.dimension)
      (children : (M.channel σ c).Enabled ψ → ComputationTree M)
      (valid : ∀ k, IsComputation M
        (if M.advance σ c k.val then rest else σ :: rest)
        (M.successor σ c k.val) ((M.channel σ c).branch ψ k) (children k)) :
      IsComputation M (σ :: rest) c ψ (.node σ c ψ children)

structure AcceptanceSemantics {α : Type*} [Fintype α] (M : AQFA α) where
  truth : ComputationTree M → Prop
  leaf_truth : ∀ c ψ, truth (.leaf c ψ) ↔ c ∈ M.accepting
  existential_truth : ∀ σ c ψ children, M.kind c = .existential →
    (truth (.node σ c ψ children) ↔ ∃ k, truth (children k))
  universal_truth : ∀ σ c ψ children, M.kind c = .universal →
    (truth (.node σ c ψ children) ↔ ∀ k, truth (children k))

def AcceptanceSemantics.language {α : Type*} [Fintype α] {M : AQFA α}
    (S : AcceptanceSemantics M) : Set (List α) :=
  {w | ∃ tree, IsComputation M (markedInput w) M.initialClassical
    (basisState M.initialQuantum) tree ∧ S.truth tree}

def AcceptanceSemantics.IsEmpty {α : Type*} [Fintype α] {M : AQFA α}
    (S : AcceptanceSemantics M) : Prop :=
  ∀ w, w ∉ S.language

/-- The Boolean acceptance semantics of a realtime alternating quantum finite
automaton. Enabled outcomes carry normalized pure states; head movement permits
at most two steps per symbol. Finished leaves test the accepting classical states,
existential nodes test some child, and universal nodes test every child. The
language tests the root after processing both end-markers; emptiness means that
this language has no words. All-existential and all-universal controls specialize
the model to nondeterministic and universal quantum finite automata.

Source: Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, "Alternating, private
alternating, and quantum alternating realtime automata", Logical Methods in
Computer Science 15(3), 2019, paper 22, Section 4, arXiv:1407.0334v5,
doi:10.23638/LMCS-15(3:22)2019. -/
def_wanted acceptanceSemantics {α : Type*} [Fintype α] (M : AQFA α) :
  AcceptanceSemantics M

end

end AlternatingQuantumFiniteAutomata
