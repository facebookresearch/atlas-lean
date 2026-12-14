/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.TransitionMinimal
public import CSLibExt.Computability.Languages.Congruences.Universal
public import CSLibExt.Computability.Automata.DA.MathlibDFA

/-!
# The syntactic monoid is the transition monoid of the minimal DFA

`TransitionMinimal.lean` identifies the syntactic monoid with the transition monoid of an
arbitrary accessible, state-separated DFA. What was missing is the instantiation at the
canonical minimal automata: Mathlib's `Language.toDFA`, the reindexed presentation
`Cslib.Language.minimizedDFA`, and the upstream canonical automaton
`Cslib.Automata.DA.FinAcc.NerodeCongruenceDA`. This file proves that all three are
accessible and state-separated (a DFA is state-separated when the map sending a state to
its continuation language is injective, and the continuation language of a residual state
is the residual itself), and instantiates the isomorphism at each of them. The upstream
case goes through the general fact that state-separatedness and accessibility are
preserved by reindexing states, applied to
`Cslib.Automata.DA.FinAcc.reindex_nerodeCongruenceDA`.

## Main results

* `Cslib.Language.toDFA_stateSeparated`, `Cslib.Language.minimizedDFA_stateSeparated`,
  `Cslib.Language.nerodeCongruenceDA_stateSeparated`: the three canonical minimal automata
  are state-separated.
* `Cslib.Language.syntacticMonoidEquivTransitionMonoidToDFA`,
  `Cslib.Language.syntacticMonoidEquivTransitionMonoidMinimizedDFA`,
  `Cslib.Language.syntacticMonoidEquivTransitionMonoidNerodeCongruenceDA`: the syntactic
  monoid is canonically isomorphic to the transition monoid of each of them, with
  `[simp]` morphism lemmas
  (`..._morphism_*`) giving the value on `syntacticMorphism` terms as
  `toTransitionMonoid`. The specializations are built by transporting the general
  equivalence along the `accepts` equalities (`accepts_toDFA`,
  `minimizedDFA_accepts`, `language_toDFA` + `nerodeCongruenceDA_language_eq`,
  via the shared `syntacticMonoidEquivTransport` helper); the morphism lemmas are what
  make them usable through the public API without unfolding those transports. The
  transport direction is the one that makes the morphism lemmas hold: the
  specialization sends the syntactic class of a word to the transition monoid element
  of that word, directly, with no `▸` cast in the statement.
-/

@[expose] public section

open scoped Computability

namespace Cslib.Language

universe u v

variable {Symbol : Type u} {State : Type v}

/-- Two states are equivalent exactly when their continuation languages agree. -/
theorem stateEquivalent_iff_acceptsFrom_eq (M : DFA Symbol State) {p q : State} :
    StateEquivalent M p q ↔ M.acceptsFrom p = M.acceptsFrom q := by
  rw [stateEquivalent_iff]
  constructor
  · intro h
    ext w
    rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom]
    exact h w
  · intro h w
    rw [← DFA.mem_acceptsFrom, ← DFA.mem_acceptsFrom, h]

/-- **Injective continuation languages give state separation.**
A deterministic automaton is state-separated (any two equivalent states are equal) when there is an
injective map $f$ from states to languages with $f(q)$ equal to the language accepted from $q$, for
every state $q$. No finiteness of the states is assumed. -/
theorem StateSeparated.of_acceptsFrom_eq {M : DFA Symbol State}
    {f : State → Language Symbol} (hf : ∀ q, M.acceptsFrom q = f q)
    (hinj : Function.Injective f) : StateSeparated M := by
  intro p q hpq
  apply hinj
  rw [← hf p, ← hf q]
  exact (stateEquivalent_iff_acceptsFrom_eq M).mp hpq

/-- **Reindexing states keeps continuation languages.**
For a deterministic automaton $M$, a bijection $e$ from its states to another set and a state $q$,
the language accepted from $e(q)$ in the automaton with states renamed along $e$ equals the language
accepted from $q$ in $M$. No finiteness of the states is assumed. -/
theorem acceptsFrom_reindex (M : DFA Symbol State) {State' : Type*} (e : State ≃ State')
    (q : State) : (DFA.reindex e M).acceptsFrom (e q) = M.acceptsFrom q := by
  ext w
  simp [DFA.mem_acceptsFrom, DFA.evalFrom_reindex]

/-- **Reindexing states keeps state separation.**
For a deterministic automaton $M$ and a bijection $e$ from its states to another set, the automaton
with states renamed along $e$ is state-separated if and only if $M$ is. No finiteness of the states
is assumed. -/
theorem stateSeparated_reindex (M : DFA Symbol State) {State' : Type*} (e : State ≃ State') :
    StateSeparated (DFA.reindex e M) ↔ StateSeparated M := by
  constructor
  · intro h p q hpq
    have h' : StateEquivalent (DFA.reindex e M) (e p) (e q) := by
      rw [stateEquivalent_iff_acceptsFrom_eq, acceptsFrom_reindex,
        acceptsFrom_reindex]
      exact (stateEquivalent_iff_acceptsFrom_eq M).mp hpq
    exact e.injective (h h')
  · intro h p' q' hpq'
    have h' : StateEquivalent M (e.symm p') (e.symm q') := by
      rw [stateEquivalent_iff_acceptsFrom_eq]
      have h2 := (stateEquivalent_iff_acceptsFrom_eq (DFA.reindex e M)).mp hpq'
      rw [← acceptsFrom_reindex M e (e.symm p'), ← acceptsFrom_reindex M e (e.symm q'),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h2
    exact e.symm.injective (h h')

/-- **Reindexing states keeps accessibility.**
For a deterministic automaton $M$ and a bijection $e$ from its states to another set, the automaton
with states renamed along $e$ is accessible (every state is reachable from the start) if and only if
$M$ is. No finiteness of the states is assumed. -/
theorem accessible_reindex (M : DFA Symbol State) {State' : Type*} (e : State ≃ State') :
    Accessible (DFA.reindex e M) ↔ Accessible M := by
  constructor
  · intro h q
    obtain ⟨x, hx⟩ := h (e q)
    refine ⟨x, e.injective ?_⟩
    rw [DFA.eval_reindex] at hx
    exact hx
  · intro h q'
    obtain ⟨x, hx⟩ := h (e.symm q')
    refine ⟨x, ?_⟩
    rw [DFA.eval_reindex, hx, Equiv.apply_symm_apply]

/-- **Running the residual automaton takes left quotients.**
For a language $L$, a residual $q$ of $L$ and a word $w$, running the residual automaton of $L$ from
$q$ on $w$ ends in the residual $w^{-1} q$, the left quotient of $q$ by $w$. -/
theorem evalFrom_toDFA_val (L : Language Symbol) (q : Set.range L.leftQuotient)
    (w : List Symbol) : (L.toDFA.evalFrom q w).val = q.val.leftQuotient w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, Language.step_toDFA,
      show a :: w = [a] ++ w from rfl, Language.leftQuotient_append]

/-- **Continuation languages of the residual automaton.**
For a language $L$ and a residual $q$ of $L$ (a left quotient $w^{-1}L$), the language accepted from
$q$ in the residual automaton of $L$ is $q$ itself. -/
theorem acceptsFrom_toDFA (L : Language Symbol) (q : Set.range L.leftQuotient) :
    L.toDFA.acceptsFrom q = q.val := by
  ext w
  simp only [DFA.mem_acceptsFrom, evalFrom_toDFA_val, Language.mem_accept_toDFA,
    Language.mem_leftQuotient, List.append_nil]

/-- **The residual automaton is state-separated.**
For every language $L$, the residual automaton of $L$ is state-separated: distinct residuals, as
states, accept distinct languages, since the language accepted from a residual is the residual
itself. -/
theorem toDFA_stateSeparated (L : Language Symbol) : StateSeparated L.toDFA :=
  StateSeparated.of_acceptsFrom_eq (fun q => acceptsFrom_toDFA L q) Subtype.val_injective

/-- **Continuation languages of the minimized automaton.**
For a deterministic automaton $M$ and a state $q$ of its minimized presentation, whose states are
the residuals of the accepted language reachable from the start, the language accepted from $q$ is
the residual $q$ itself. No finiteness of the states is assumed. -/
theorem acceptsFrom_minimizedDFA (M : DFA Symbol State) (q : reachableResiduals M) :
    (minimizedDFA M).acceptsFrom q = q.val := by
  have h := acceptsFrom_reindex M.accepts.toDFA (leftQuotientEquivReachableResiduals M)
    ((leftQuotientEquivReachableResiduals M).symm q)
  rw [Equiv.apply_symm_apply, acceptsFrom_toDFA,
    leftQuotientEquivReachableResiduals_symm_val] at h
  exact h

/-- **The minimized automaton is state-separated.**
For every deterministic automaton $M$, its minimized presentation, whose states are the residuals of
its language reachable from the start, is state-separated: distinct states accept distinct
languages. No finiteness of the states is assumed. -/
theorem minimizedDFA_stateSeparated (M : DFA Symbol State) :
    StateSeparated (minimizedDFA M) :=
  StateSeparated.of_acceptsFrom_eq (fun q => acceptsFrom_minimizedDFA M q)
    Subtype.val_injective

/-- **The Nerode automaton is state-separated.**
For every language $L$, the Nerode automaton of $L$ is state-separated: distinct states accept
distinct languages. It is the residual automaton of $L$ with its states renamed
(`Cslib.Automata.DA.FinAcc.reindex_nerodeCongruenceDA`). -/
theorem nerodeCongruenceDA_stateSeparated {Alpha : Type} (l : Language Alpha) :
    StateSeparated (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA) := by
  have h := toDFA_stateSeparated l
  rw [← Cslib.Automata.DA.FinAcc.reindex_nerodeCongruenceDA l] at h
  exact (stateSeparated_reindex _ _).mp h

/-- **The Nerode automaton is accessible.**
For every language $L$, the Nerode automaton of $L$ is accessible: every state is reachable from the
start. -/
theorem nerodeCongruenceDA_accessible {Alpha : Type} (l : Language Alpha) :
    Accessible (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA) := by
  have h := toDFA_accessible l
  rw [← Cslib.Automata.DA.FinAcc.reindex_nerodeCongruenceDA l] at h
  exact (accessible_reindex _ _).mp h

/-- **The Nerode automaton accepts its language.**
For every language $L$, the Nerode automaton of $L$, the deterministic automaton whose states are
the classes of words under the Nerode congruence of $L$, accepts exactly $L$. -/
theorem nerodeCongruenceDA_accepts {Alpha : Type} (l : Language Alpha) :
    (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA).accepts = l := by
  rw [Cslib.Automata.DA.FinAcc.language_toDFA]
  exact _root_.Language.nerodeCongruenceDA_language_eq l

/-- **Transporting the isomorphism along an equality of languages.**
For languages $L_1 = L_2$, a deterministic automaton $M$ and a monoid isomorphism from the syntactic
monoid of $L_1$ to the transition monoid of $M$, the transported isomorphism is the corresponding
isomorphism from the syntactic monoid of $L_2$ to the transition monoid of $M$. It sends the
syntactic class of a word to the same transition as the original. No finiteness of the states is
assumed. -/
noncomputable def syntacticMonoidEquivTransport {Symbol : Type u}
    {L₁ L₂ : Language Symbol} {M : DFA Symbol State} (h : L₁ = L₂)
    (e : SyntacticMonoid L₁ ≃* TransitionMonoid M) : SyntacticMonoid L₂ ≃* TransitionMonoid M :=
  h ▸ e

/-- **Transporting the isomorphism keeps its values on words.**
For languages $L_1 = L_2$, a deterministic automaton $M$ and a monoid isomorphism $e$ from the
syntactic monoid of $L_1$ to the transition monoid of $M$, the isomorphism obtained by transporting
$e$ along the equality sends the syntactic class of a word $x$ for $L_2$ to $e$ of the syntactic
class of $x$ for $L_1$. No finiteness of the states is assumed. -/
theorem syntacticMonoidEquivTransport_morphism {Symbol : Type u}
    {L₁ L₂ : Language Symbol} {M : DFA Symbol State} (h : L₁ = L₂)
    (e : SyntacticMonoid L₁ ≃* TransitionMonoid M) (x : FreeMonoid Symbol) :
    syntacticMonoidEquivTransport h e (x : SyntacticMonoid L₂) =
      e (x : SyntacticMonoid L₁) := by
  subst h
  rfl

/-- **The syntactic monoid is the transition monoid of the residual automaton.**
For every language $L$, the syntactic monoid of $L$ is isomorphic, as a monoid, to the transition
monoid of the residual automaton of $L$, the deterministic automaton whose states are the residuals
$w^{-1} L$. -/
noncomputable def syntacticMonoidEquivTransitionMonoidToDFA (L : Language Symbol) :
    SyntacticMonoid L ≃* TransitionMonoid L.toDFA :=
  syntacticMonoidEquivTransport (Language.accepts_toDFA (L := L))
    (syntacticMonoidEquivTransitionMonoid L.toDFA (toDFA_accessible L) (toDFA_stateSeparated L))

/-- **The isomorphism for the residual automaton on words.**
For a language $L$, the canonical isomorphism from the syntactic monoid of $L$ to the transition
monoid of the residual automaton of $L$ sends the syntactic class of each word $x$ to the transition
of the automaton induced by $x$. -/
@[simp]
theorem syntacticMonoidEquivTransitionMonoidToDFA_morphism (L : Language Symbol)
    (x : FreeMonoid Symbol) :
    syntacticMonoidEquivTransitionMonoidToDFA L (x : SyntacticMonoid L) =
      toTransitionMonoid L.toDFA x := by
  simp only [syntacticMonoidEquivTransitionMonoidToDFA,
    syntacticMonoidEquivTransport_morphism]
  change (syntacticMonoidEquivTransitionMonoid L.toDFA (toDFA_accessible L)
    (toDFA_stateSeparated L)) ((syntacticMorphism L.toDFA.accepts) x) =
    toTransitionMonoid L.toDFA x
  exact syntacticMonoidEquivTransitionMonoid_morphism L.toDFA (toDFA_accessible L)
    (toDFA_stateSeparated L) x

/-- **The syntactic monoid is the transition monoid of the minimized presentation.**
For a deterministic automaton $M$, the syntactic monoid of the language of $M$ is isomorphic, as a
monoid, to the transition monoid of the minimized presentation of $M$, whose states are the
residuals of that language reachable from the start. -/
noncomputable def syntacticMonoidEquivTransitionMonoidMinimizedDFA (M : DFA Symbol State) :
    SyntacticMonoid M.accepts ≃* TransitionMonoid (minimizedDFA M) :=
  syntacticMonoidEquivTransport (minimizedDFA_accepts M)
    (syntacticMonoidEquivTransitionMonoid (minimizedDFA M) (minimizedDFA_accessible M)
      (minimizedDFA_stateSeparated M))

/-- **The isomorphism for the minimized automaton on words.**
For a deterministic automaton $M$, the canonical isomorphism from the syntactic monoid of the
language of $M$ to the transition monoid of its minimized presentation sends the syntactic class of
each word $x$ to the transition of the minimized automaton induced by $x$. No finiteness of the
states is assumed. -/
@[simp]
theorem syntacticMonoidEquivTransitionMonoidMinimizedDFA_morphism (M : DFA Symbol State)
    (x : FreeMonoid Symbol) :
    syntacticMonoidEquivTransitionMonoidMinimizedDFA M (x : SyntacticMonoid M.accepts) =
      toTransitionMonoid (minimizedDFA M) x := by
  simp only [syntacticMonoidEquivTransitionMonoidMinimizedDFA,
    syntacticMonoidEquivTransport_morphism]
  change (syntacticMonoidEquivTransitionMonoid (minimizedDFA M) (minimizedDFA_accessible M)
    (minimizedDFA_stateSeparated M)) ((syntacticMorphism (minimizedDFA M).accepts) x) =
    toTransitionMonoid (minimizedDFA M) x
  exact syntacticMonoidEquivTransitionMonoid_morphism (minimizedDFA M)
    (minimizedDFA_accessible M) (minimizedDFA_stateSeparated M) x

/-- **The syntactic monoid is the transition monoid of the Nerode automaton.**
For every language $L$, the syntactic monoid of $L$ is isomorphic, as a monoid, to the transition
monoid of the Nerode automaton of $L$. -/
noncomputable def syntacticMonoidEquivTransitionMonoidNerodeCongruenceDA
    {Alpha : Type} (l : Language Alpha) :
    SyntacticMonoid l ≃* TransitionMonoid
      (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA) :=
  syntacticMonoidEquivTransport (nerodeCongruenceDA_accepts l)
    (syntacticMonoidEquivTransitionMonoid _
      (nerodeCongruenceDA_accessible l) (nerodeCongruenceDA_stateSeparated l))

/-- **The isomorphism for the Nerode automaton on words.**
For a language $L$, the canonical isomorphism from the syntactic monoid of $L$ to the transition
monoid of the Nerode automaton of $L$ sends the syntactic class of each word $x$ to the transition
of the automaton induced by $x$. -/
@[simp]
theorem syntacticMonoidEquivTransitionMonoidNerodeCongruenceDA_morphism {Alpha : Type}
    (l : Language Alpha) (x : FreeMonoid Alpha) :
    syntacticMonoidEquivTransitionMonoidNerodeCongruenceDA l (x : SyntacticMonoid l) =
      toTransitionMonoid (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA) x := by
  simp only [syntacticMonoidEquivTransitionMonoidNerodeCongruenceDA,
    syntacticMonoidEquivTransport_morphism]
  change (syntacticMonoidEquivTransitionMonoid _
    (nerodeCongruenceDA_accessible l) (nerodeCongruenceDA_stateSeparated l))
      ((syntacticMorphism (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA).accepts) x) =
    toTransitionMonoid (Cslib.Automata.DA.FinAcc.toDFA l.NerodeCongruenceDA) x
  exact syntacticMonoidEquivTransitionMonoid_morphism _
    (nerodeCongruenceDA_accessible l) (nerodeCongruenceDA_stateSeparated l) x

end Cslib.Language
