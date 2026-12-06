/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Data.OmegaSequence.Parity
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Register transducer synthesis from data-word specifications
-/

@[expose] public section

namespace Cslib.RegisterTransducerSynthesisWanted

/-- Boolean tests against a finite set of registers. -/
inductive Test (r : ℕ) where
  | tru
  | fls
  | eq (register : Fin r)
  | ne (register : Fin r)
  | neg (test : Test r)
  | conj (left right : Test r)
  | disj (left right : Test r)

/-- Infinite sequences of labelled data. -/
abbrev DataWord (α D : Type*) := ωSequence (α × D)

/-- Relational words, with one input and one output per position. -/
abbrev RelationalWord (i o : ℕ) (D : Type*) :=
  ωSequence ((Fin i × D) × (Fin o × D))

/-- The alternating input/output sequence associated with a relational word. -/
def interleave {i o : ℕ} {D : Type*} (w : RelationalWord i o D) :
    DataWord (Fin i ⊕ Fin o) D :=
  ωSequence.mk fun n =>
    if n % 2 = 0 then (Sum.inl (w (n / 2)).1.1, (w (n / 2)).1.2)
    else (Sum.inr (w (n / 2)).2.1, (w (n / 2)).2.2)

/-- A guarded transition with a register assignment. -/
structure Transition (α : Type*) (n r : ℕ) where
  source : Fin n
  label : α
  guard : Test r
  assign : Finset (Fin r)
  target : Fin n

/-- A register automaton with priorities in `1, …, maxPriority`. -/
structure Automaton (α : Type*) (n r : ℕ) where
  initial : Fin n
  transitions : Set (Transition α n r)
  maxPriority : ℕ
  priority : Fin n → ℕ
  priority_mem : ∀ q, 1 ≤ priority q ∧ priority q ≤ maxPriority

/-- Specification automata start in an input state and alternate input and output states. -/
structure SpecificationAutomaton (i o : ℕ) where
  states : ℕ
  registers : ℕ
  automaton : Automaton (Fin i ⊕ Fin o) states registers
  inputState : Fin states → Bool
  initial_input : inputState automaton.initial = true
  alternates : ∀ t ∈ automaton.transitions,
    match t.label with
    | .inl _ => inputState t.source = true ∧ inputState t.target = false
    | .inr _ => inputState t.source = false ∧ inputState t.target = true

/-- Nondeterministic and universal interpretations of a register automaton. -/
inductive Reading where
  | nondeterministic
  | universal

/-- A specification automaton together with its acceptance interpretation. -/
abbrev Specification (i o : ℕ) := Reading × SpecificationAutomaton i o

/-- An action stores the current datum, emits a label and a register, and changes state. -/
structure Action (o n r : ℕ) where
  assign : Finset (Fin r)
  label : Fin o
  outputRegister : Fin r
  target : Fin n

/-- A complete register transducer, indexed by the exact register equality profile.

A profile is the set of registers equal to the current datum. It denotes the Boolean test
requiring equality at precisely those registers and inequality at every other register.
These tests partition all valuations and data, so the total function `transition` permits
arbitrary deterministic comparison-dependent branching. -/
structure Transducer (i o : ℕ) where
  states : ℕ
  registers : ℕ
  initial : Fin states
  transition : Fin states → Fin i → Finset (Fin registers) →
    Action o states registers

/-- The exact equality profile of a datum in the current register valuation. -/
noncomputable def equalityProfile {r : ℕ} {D : Type*} (τ : Fin r → D) (d : D) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun j => τ j = d

/-- Total input-to-output functions, with causality specified by `Causal`. -/
abbrev Implementation (i o : ℕ) (D : Type*) := DataWord (Fin i) D → DataWord (Fin o) D

/-- An implementation's output depends only on the input prefix through the current position. -/
def Causal {i o : ℕ} {D : Type*} (f : Implementation i o D) : Prop :=
  ∀ u v k, (∀ j ≤ k, u j = v j) → f u k = f v k

/-- The semantics of register tests, automata, transducers and their realizability problem.

All semantic operations are specified by equations or equivalences, including the operational
recurrence for transducers. A run is an infinite configuration sequence; its transitions are
witnessed at every position. `RTBounded` and `RT` classify induced functions, allowing distinct
transducers to implement the same function. -/
structure SynthesisSemantics (D : Type*) (d₀ : D) (i o : ℕ) where
  holds : {r : ℕ} → Test r → (Fin r → D) → D → Prop
  holds_tru : ∀ r τ d, @holds r .tru τ d
  holds_fls : ∀ r τ d, ¬ @holds r .fls τ d
  holds_eq : ∀ r j τ d, @holds r (.eq j) τ d ↔ τ j = d
  holds_ne : ∀ r j τ d, @holds r (.ne j) τ d ↔ τ j ≠ d
  holds_neg : ∀ r φ τ d, @holds r (.neg φ) τ d ↔ ¬ holds φ τ d
  holds_conj : ∀ r φ ψ τ d,
    @holds r (.conj φ ψ) τ d ↔ holds φ τ d ∧ holds ψ τ d
  holds_disj : ∀ r φ ψ τ d,
    @holds r (.disj φ ψ) τ d ↔ holds φ τ d ∨ holds ψ τ d
  update : {r : ℕ} → (Fin r → D) → Finset (Fin r) → D → (Fin r → D)
  update_spec : ∀ r τ A d j, @update r τ A d j = if j ∈ A then d else τ j
  isRun : {α : Type} → {n r : ℕ} → Automaton α n r → DataWord α D →
    (ℕ → Fin n × (Fin r → D)) → Prop
  isRun_spec : ∀ (α : Type) n r (a : Automaton α n r) w γ,
    isRun a w γ ↔ γ 0 = (a.initial, fun _ => d₀) ∧
      ∀ k, ∃ t ∈ a.transitions,
        t.source = (γ k).1 ∧ t.label = (w k).1 ∧
        holds t.guard (γ k).2 (w k).2 ∧
        γ (k + 1) = (t.target, update (γ k).2 t.assign (w k).2)
  accepting : {α : Type} → {n r : ℕ} → Automaton α n r →
    (ℕ → Fin n × (Fin r → D)) → Prop
  accepting_spec : ∀ (α : Type) n r (a : Automaton α n r) γ,
    accepting a γ ↔ ωSequence.ParityEven (ωSequence.mk fun k => a.priority (γ k).1)
  nondeterministicLanguage : {α : Type} → {n r : ℕ} → Automaton α n r →
    Set (DataWord α D)
  nondeterministic_spec : ∀ (α : Type) n r (a : Automaton α n r) w,
    w ∈ nondeterministicLanguage a ↔ ∃ γ, isRun a w γ ∧ accepting a γ
  universalLanguage : {α : Type} → {n r : ℕ} → Automaton α n r →
    Set (DataWord α D)
  universal_spec : ∀ (α : Type) n r (a : Automaton α n r) w,
    w ∈ universalLanguage a ↔ ∀ γ, isRun a w γ → accepting a γ
  deterministic : {α : Type} → {n r : ℕ} → Automaton α n r → Prop
  deterministic_spec : ∀ (α : Type) n r (a : Automaton α n r),
    deterministic a ↔ ∀ t ∈ a.transitions, ∀ u ∈ a.transitions,
      t.source = u.source → t.label = u.label → t ≠ u →
      ∀ τ d, ¬ (holds t.guard τ d ∧ holds u.guard τ d)
  language : Specification i o → Set (RelationalWord i o D)
  language_spec : ∀ s w, w ∈ language s ↔
    match s.1 with
    | .nondeterministic => interleave w ∈ nondeterministicLanguage s.2.automaton
    | .universal => interleave w ∈ universalLanguage s.2.automaton
  configuration : (t : Transducer i o) → DataWord (Fin i) D →
    ℕ → Fin t.states × (Fin t.registers → D)
  configuration_zero : ∀ t w, configuration t w 0 = (t.initial, fun _ => d₀)
  configuration_succ : ∀ t w k,
    let γ := configuration t w k
    let a := t.transition γ.1 (w k).1 (equalityProfile γ.2 (w k).2)
    configuration t w (k + 1) = (a.target, update γ.2 a.assign (w k).2)
  output : Transducer i o → Implementation i o D
  output_spec : ∀ t w k,
    let γ := configuration t w k
    let a := t.transition γ.1 (w k).1 (equalityProfile γ.2 (w k).2)
    output t w k = (a.label, (configuration t w (k + 1)).2 a.outputRegister)
  output_causal : ∀ t, Causal (output t)
  behavior : Implementation i o D → Set (RelationalWord i o D)
  behavior_spec : ∀ f v, v ∈ behavior f ↔
    ∃ w : DataWord (Fin i) D, v = ωSequence.mk fun k => (w k, f w k)
  realizes : Set (RelationalWord i o D) → Implementation i o D → Prop
  realizes_spec : ∀ S f, realizes S f ↔ behavior f ⊆ S
  RTBounded : ℕ → Set (Implementation i o D)
  RTBounded_spec : ∀ k f, f ∈ RTBounded k ↔
    ∃ t : Transducer i o, t.registers ≤ k ∧ output t = f
  RT : Set (Implementation i o D)
  RT_spec : ∀ f, f ∈ RT ↔ ∃ k, f ∈ RTBounded k
  Real : (S : Set (Specification i o)) → Set (Implementation i o D) →
    {s : Specification i o // s ∈ S} → Prop
  Real_spec : ∀ S I s, Real S I s ↔ ∃ f ∈ I, Causal f ∧ realizes (language s.val) f

/-- Register transducer synthesis from data-word specifications: construct the semantics of
Boolean register tests, finite register automata with even max-parity acceptance under the
nondeterministic and universal readings and mutually exclusive guards for determinism,
alternating specification automata, and complete finite register transducers. Registers
initially contain `d₀`; tests use the current valuation, assignments precede output, and output
is the content of the selected register. The construction includes induced functions and
interleavings, realization by language inclusion, `RT[k]`, their union `RT`, and the
`Real(S, I)` problem for arbitrary specification and implementation classes.

The data domain is countably infinite with an arbitrary distinguished value. Finite
alphabets, states and registers are represented by `Fin` types of their cardinalities;
no nonemptiness is imposed beyond the initial state and the action's output register.
Exact equality profiles give the complete, mutually exclusive tests used to select a
transducer action. As in Section 2.1 of the source, implementations are causal: their outputs
depend only on the finite input history through the current input. This is a definition of the
synthesis setting, without an assertion of
decidability or an algorithm solving its realizability problem.

Source: Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word
Transducers", Logical Methods in Computer Science 17(1), paper 22 (2021),
DOI: 10.23638/LMCS-17(1:22)2021; arXiv:1905.03538v5, Sections 1–2. -/
public def_wanted register_transducer_synthesis_wanted
    (D : Type*) [Countable D] [Infinite D] (d₀ : D) (i o : ℕ) :
    SynthesisSemantics D d₀ i o

end Cslib.RegisterTransducerSynthesisWanted
