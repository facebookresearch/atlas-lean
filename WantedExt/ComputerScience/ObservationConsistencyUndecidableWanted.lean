/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Deterministic

/-!
# Observation consistency is undecidable for one-turn deterministic pushdown automata

Komenda and Masopust, *Hierarchical Supervisory Control Under Partial Observation: Normality*,
IEEE Trans. Automat. Control 68 (2023), 7286–7298 (arXiv:2203.01444v3, Theorem 19), show that
observation consistency of a prefix-closed language is undecidable when the language is given by a
one-turn deterministic pushdown automaton. The proof reduces the Post correspondence problem.

Pushdown automata `Cslib.Automata.PDA` carry their types of states and stack symbols, so they are
not inputs of computable functions. An instance of the problem is therefore given as concrete
data, `EncodedInstance`: a pushdown automaton with natural numbers as states, stack symbols and
input letters, listed by its finitely many transitions, together with a list of accepting states
and the lists of letters forming the alphabet, the high-level events and the observable events.
Since the problem is a promise problem (the input is promised to be a one-turn deterministic
pushdown automaton accepting a prefix-closed language), undecidability says that no predicate
decidable by a multi-stack machine agrees with observation consistency on all valid instances.

Only the observation-consistency half of the source's Theorem 19 is stated: the source's argument
for modified observation consistency does not cover the prefix-closed language it builds.
-/

@[expose] public section

namespace Cslib.SupervisoryControl.ObservationConsistency

open Cslib.Automata Cslib.Decidability

section Languages

variable {α : Type*} [DecidableEq α]

/-- **Natural projection.** For a finite set $A$ of letters, the projection $R : \Sigma^* \to
A^*$ deletes from a word every letter outside $A$, keeping the remaining letters in order. -/
def proj (A : Finset α) (w : List α) : List α :=
  w.filter fun a => a ∈ A

/-- **Prefix-closed language.** A language $L$ is prefix-closed when every prefix of a word of
$L$ again lies in $L$. -/
def IsPrefixClosed (L : Language α) : Prop :=
  ∀ w ∈ L, ∀ u : List α, u <+: w → u ∈ L

/-- **Observation consistency.** Let $\Sigma_{hi}$ be a set of high-level events and $\Sigma_o$
a set of observable events, let $Q$ be the projection onto $\Sigma_{hi}$, $P$ the projection
onto $\Sigma_o$, and $P_{hi}$ the projection onto $\Sigma_{hi} \cap \Sigma_o$. A language $L$ is
observation consistent when for all $t, t' \in Q(L)$ with $P_{hi}(t) = P_{hi}(t')$ there are
$s, s' \in L$ with $Q(s) = t$, $Q(s') = t'$ and $P(s) = P(s')$.
(Komenda and Masopust define this for prefix-closed languages $L$.) -/
def ObservationConsistent (hi o : Finset α) (L : Language α) : Prop :=
  ∀ t t' : List α, (∃ u ∈ L, proj hi u = t) → (∃ u' ∈ L, proj hi u' = t') →
    proj (hi ∩ o) t = proj (hi ∩ o) t' →
      ∃ s ∈ L, ∃ s' ∈ L, proj hi s = t ∧ proj hi s' = t' ∧ proj o s = proj o s'

end Languages

section Automata

variable {T σ Γ : Type*}

/-- **Language accepted by final state.** For a pushdown automaton $M$ and a set $F$ of
accepting states, the language accepted by final state consists of the words $w$ such that the
initial configuration of $M$ on $w$ derives, in zero or more steps, a configuration whose state
lies in $F$ and which has no remaining input; its stack contents are arbitrary. -/
def acceptsByFinalState (M : PDA T σ Γ) (F : Set σ) : Language T :=
  {w | ∃ c : PDA.Config T σ Γ, M.Derives (M.initConfig w) c ∧ c.input = [] ∧ c.state ∈ F}

/-- **One-turn pushdown automaton.** A pushdown automaton $M$ is one-turn when along every
computation from an initial configuration its stack first only grows and then only shrinks:
once a step has made the stack shorter, no later step makes it longer. Steps that keep the stack
height are allowed in both phases. -/
def IsOneTurn (M : PDA T σ Γ) : Prop :=
  ∀ (w : List T) (c₁ c₂ c₃ c₄ : PDA.Config T σ Γ),
    M.Derives (M.initConfig w) c₁ → PDA.Step M c₁ c₂ → M.Derives c₂ c₃ → PDA.Step M c₃ c₄ →
      c₂.stack.length < c₁.stack.length → c₄.stack.length ≤ c₃.stack.length

end Automata

/-- **Encoded instance of the observation-consistency problem.** A pushdown automaton whose states,
stack symbols and input letters are natural numbers, given by a list of transitions
$((q, a, \gamma), (q', u))$, meaning that in state $q$, reading the input option $a$ (a letter, or
none for an $\varepsilon$-move) with top stack symbol $\gamma$, it may move to state $q'$ and
replace $\gamma$ by the list $u$; together with a start state, an initial stack symbol, a list
of accepting states, and lists of letters forming the alphabet $\Sigma$, the high-level events
$\Sigma_{hi}$ and the observable events $\Sigma_o$. -/
structure EncodedInstance where
  /-- The transitions `((q, a, γ), (q', u))`. -/
  trans : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ))
  /-- The start state. -/
  start : ℕ
  /-- The initial stack symbol. -/
  startStack : ℕ
  /-- The accepting states. -/
  accept : List ℕ
  /-- The letters of the alphabet `Σ`. -/
  alphabet : List ℕ
  /-- The high-level events `Σ_hi`. -/
  high : List ℕ
  /-- The observable events `Σ_o`. -/
  observable : List ℕ

namespace EncodedInstance

/-- **Encoded instances as tuples.** The bijection between encoded instances and tuples of their
transition list, start state, initial stack symbol, accepting states, alphabet, high-level events
and observable events. -/
def equivProd : EncodedInstance ≃
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ where
  toFun I := (I.trans, I.start, I.startStack, I.accept, I.alphabet, I.high, I.observable)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encoded instances are coded by natural numbers through their tuple of components. -/
instance instPrimcodable : Primcodable EncodedInstance :=
  Primcodable.ofEquiv _ equivProd

/-- **Pushdown automaton of an instance.** The pushdown automaton with states, stack symbols and
input letters in $\mathbb{N}$ whose transitions from state $q$ on input option $a$ with top
symbol $\gamma$ are the pairs $(q', u)$ with $((q, a, \gamma), (q', u))$ listed in the instance,
and whose start state and initial stack symbol are those of the instance. -/
def toPDA (I : EncodedInstance) : PDA ℕ ℕ ℕ where
  step q a γ := ((I.trans.filter fun e => e.1 = ((q, a), γ)).map Prod.snd).toFinset
  start := I.start
  startStack := I.startStack

/-- **Language of an instance.** The language accepted, by final state, by the pushdown automaton
of the instance with the listed accepting states. -/
def language (I : EncodedInstance) : Language ℕ :=
  acceptsByFinalState I.toPDA {q | q ∈ I.accept}

/-- **Valid instance.** An instance is valid when its pushdown automaton is finitely supported,
deterministic and one-turn, its language is prefix-closed and uses only letters of the alphabet
$\Sigma$, and the high-level and observable events are subsets of $\Sigma$. -/
def IsValid (I : EncodedInstance) : Prop :=
  I.toPDA.FinitelySupported ∧ I.toPDA.IsDeterministic ∧ IsOneTurn I.toPDA ∧
    IsPrefixClosed I.language ∧ (∀ w ∈ I.language, ∀ a ∈ w, a ∈ I.alphabet) ∧
    (∀ a ∈ I.high, a ∈ I.alphabet) ∧ ∀ a ∈ I.observable, a ∈ I.alphabet

end EncodedInstance

open EncodedInstance in
/-- **Observation consistency is undecidable for one-turn deterministic pushdown automata.**
It is undecidable, given a one-turn deterministic pushdown automaton accepting (by final state) a
prefix-closed language $L$ over an alphabet $\Sigma$, and subalphabets
$\Sigma_{hi}, \Sigma_o \subseteq \Sigma$, whether $L$ is observation consistent: no predicate on
encoded instances that is decidable by a multi-stack machine agrees with observation
consistency of the language on every valid instance.
Source: J. Komenda and T. Masopust, *Hierarchical Supervisory Control Under Partial
Observation: Normality*, IEEE Trans. Automat. Control 68 (2023), no. 12, 7286–7298,
doi:10.1109/TAC.2023.3257232; arXiv:2203.01444v3, Theorem 19 (observation-consistency part). -/
theorem_wanted not_tm2Decidable_observationConsistent :
    ¬∃ p : EncodedInstance → Prop, TM2Decidable p ∧
      ∀ I : EncodedInstance, I.IsValid →
        (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language)

end Cslib.SupervisoryControl.ObservationConsistency
