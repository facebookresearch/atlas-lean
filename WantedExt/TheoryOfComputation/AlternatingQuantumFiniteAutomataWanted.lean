/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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

-- Truth of a computation tree: a finished leaf is true when its classical state is
-- accepting, an existential node when some child is true, and a universal node when every
-- child is true.
def ComputationTree.truth {α : Type*} [Fintype α] {M : AQFA α} : ComputationTree M → Prop
  | .leaf c _ => c ∈ M.accepting
  | .node _ c _ children =>
      match M.kind c with
      | .existential => ∃ k, (children k).truth
      | .universal => ∀ k, (children k).truth

/-- **Alternating quantum finite automata and their languages.** A realtime alternating
quantum finite automaton `M` over a finite alphabet `α` has finitely many classical
states, each existential or universal, an initial and a set of accepting classical
states, and a quantum register of finite dimension starting in a basis state. On each
step a superoperator chosen by the current symbol and classical state is applied to the
current pure state; each operation element whose outcome has nonzero probability opens a
branch carrying the normalized state, and the next classical state and whether the head
advances are functions of the symbol, the classical state and the outcome, with at most
two steps on each symbol. A word `w` is in the language of `M` when the computation tree
on `w` between its end-markers, whose nodes carry a classical and a pure quantum state,
is true: a leaf, reached after the right end-marker, when its classical state is
accepting, an existential node when some child is true and a universal node when every
child is true.

Source: Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz, "Alternating, private
alternating, and quantum alternating realtime automata", Logical Methods in Computer
Science 15(3), 2019, paper 22, Section 4, arXiv:1407.0334v5,
doi:10.23638/LMCS-15(3:22)2019. -/
def AQFA.language {α : Type*} [Fintype α] (M : AQFA α) : Set (List α) :=
  {w | ∃ tree, IsComputation M (markedInput w) M.initialClassical
    (basisState M.initialQuantum) tree ∧ tree.truth}

end

end AlternatingQuantumFiniteAutomata
