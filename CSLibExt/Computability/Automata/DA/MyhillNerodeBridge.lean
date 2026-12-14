/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The local Myhill-Nerode stack and the upstream theorems
-/
module

public import CSLibExt.Computability.Automata.DA.MathlibDFA
public import CSLibExt.Computability.Languages.Congruences.Universal

/-!
# The local Myhill-Nerode stack and the upstream theorems

`CSLibExt/Computability/Languages/Congruences/` proves the Myhill-Nerode theorem for Mathlib
`DFA`s: the quotient criterion `Cslib.Language.isRegular_iff_finite_nerodeClass`, the state lower
bound `Cslib.Language.natCard_range_leftQuotient_le_natCard_state`, the minimality criterion
`Cslib.Language.card_nerodeClass_eq_card_state_iff`, and uniqueness of the minimal automaton
`Cslib.Language.stateEquivResidualsOfSeparated`. Pinned upstream CSLib proves the same three parts
for `Cslib.Automata.DA.FinAcc` in `Cslib.Computability.Languages.MyhillNerode`:
`Language.IsRegular.iff_finite_nerodeQuotient`, `Language.dfa_num_state_min`,
`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton` and `Cslib.Automata.DA.FinAcc.unique_minimal`.
This file states how they correspond.

* `Cslib.Language.nerodeClassEquivNerodeQuotient`: the local Nerode classes are the upstream
  Nerode quotient; `Cslib.Language.finite_nerodeClass_iff_finite_nerodeQuotient` follows.
* `Cslib.Language.natCard_nerodeQuotient_le_natCard_state`: upstream `dfa_num_state_min` for a
  Mathlib `DFA`, from which the local lower bound follows.
* `Cslib.Automata.DA.FinAcc.isMinimalAutomaton_ofDFA_iff`: upstream minimality of a Mathlib `DFA`
  is the local criterion, surjectivity of `Cslib.Language.NerodeClass.toDFAState`.
* `Cslib.Automata.DA.FinAcc.isMinimalAutomaton_ofDFA_of_separated`,
  `Cslib.Automata.DA.FinAcc.unique_minimal_ofDFA` and
  `Cslib.Automata.DA.FinAcc.stateEquivResidualsOfSeparated_eq_trans`: an accessible,
  state-separated DFA is upstream-minimal, and the local equivalence
  `stateEquivResidualsOfSeparated` is the unique isomorphism of `unique_minimal`, read through
  `nerodeQuotientEquivResidual`.

The local versions stay. They are stated for Mathlib `DFA` (the representation used by
`Language.toDFA`, `DFA.reindex` and the minimization files) and for an alphabet and state type in
arbitrary universes, whereas the upstream theorems fix both to `Type`. The bridges here therefore
carry `Symbol State : Type`.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.Automata.DA.FinAcc

variable {Symbol : Type} (L : Language Symbol)

/-- **Nerode classes and the Nerode quotient.**
For a language $L$, the Nerode classes of $L$ correspond bijectively to the classes of the quotient
of
words by the Nerode right congruence of $L$, its Nerode quotient: both are identified with the left
quotients $x^{-1}L$, and the bijection is the composite of these two identifications. -/
noncomputable def nerodeClassEquivNerodeQuotient : NerodeClass L ≃ L.NerodeQuotient :=
  (nerodeClassEquivResidual L).trans (nerodeQuotientEquivResidual L).symm

/-- **The Nerode bijection respects word classes.**
The bijection between the Nerode classes of a language $L$ and the Nerode quotient of $L$ sends the
Nerode class of each word $x$ to the class of $x$ in the quotient. Equivalently, its inverse sends
the class of $x$ in the quotient to the Nerode class of $x$. -/
@[simp]
theorem nerodeClassEquivNerodeQuotient_mk (x : List Symbol) :
    nerodeClassEquivNerodeQuotient L ⟦x⟧ = ⟦x⟧ := by
  apply (nerodeQuotientEquivResidual L).injective
  simp only [nerodeClassEquivNerodeQuotient, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- **Finitely many Nerode classes in either construction.**
A language has finitely many Nerode classes if and only if its Nerode quotient is finite. Hence the
quotient form of the Myhill–Nerode theorem stated with Nerode classes and the one stated with the
Nerode
quotient are the same statement. -/
theorem finite_nerodeClass_iff_finite_nerodeQuotient :
    Finite (NerodeClass L) ↔ Finite L.NerodeQuotient :=
  Equiv.finite_iff (nerodeClassEquivNerodeQuotient L)

variable {L}

/-- **DFA state bound via the Nerode quotient.**
A DFA with a finite set of states $Q$ that accepts a language $L$ has at least as many states as the
Nerode quotient of $L$ has classes. -/
theorem natCard_nerodeQuotient_le_natCard_state {State : Type} [Finite State]
    (M : DFA Symbol State) (hM : M.accepts = L) :
    Nat.card L.NerodeQuotient ≤ Nat.card State := by
  have h := Language.dfa_num_state_min (M := ofDFA M)
  rwa [accepts_ofDFA, hM] at h

end Cslib.Language

namespace Cslib.Automata.DA.FinAcc

open Cslib.Language

variable {Symbol State : Type}

/-- **Runs of a DFA viewed as a deterministic automaton.**
Viewing a DFA $M$ as a deterministic automaton with final-state acceptance does not change its runs:
from the start state, a word $x$ leads to the state that $M$ reaches on $x$. -/
@[simp]
theorem mtr_ofDFA_start (M : DFA Symbol State) (x : List Symbol) :
    (ofDFA M).mtr (ofDFA M).start x = M.eval x :=
  (toDFA_evalFrom (ofDFA M) M.start x).symm

/-- **Minimality of a DFA through Nerode representatives.**
A DFA $M$ with finitely many states is a minimal automaton for its language $L$, meaning that it
accepts
$L$ and has exactly as many states as $L$ has Nerode classes, if and only if every state of $M$ is
reached from the start state by the chosen representative of some Nerode class of $L$. -/
theorem isMinimalAutomaton_ofDFA_iff [Finite State] (M : DFA Symbol State) :
    IsMinimalAutomaton (ofDFA M) M.accepts ↔
      Function.Surjective (NerodeClass.toDFAState (L := M.accepts) M) := by
  have := Fintype.ofFinite State
  have : Finite (NerodeClass M.accepts) :=
    Finite.of_injective _ (NerodeClass.toDFAState_injective M rfl)
  have := Fintype.ofFinite (NerodeClass M.accepts)
  rw [← card_nerodeClass_eq_card_state_iff M rfl, IsMinimalAutomaton, accepts_ofDFA,
    ← Nat.card_congr (nerodeClassEquivNerodeQuotient M.accepts), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

/-- An accessible, state-separated DFA is minimal in the upstream sense. -/
theorem isMinimalAutomaton_ofDFA_of_separated (M : DFA Symbol State)
    (hacc : Accessible M) (hsep : StateSeparated M) :
    IsMinimalAutomaton (ofDFA M) M.accepts :=
  ⟨accepts_ofDFA M, Nat.card_congr ((stateEquivResidualsOfSeparated M hacc hsep).trans
    (nerodeQuotientEquivResidual M.accepts).symm)⟩

/-- **The minimal DFA is unique up to unique isomorphism.**
For an accessible DFA $M$ with finitely many states whose distinct states have distinct continuation
languages, there is exactly one bijection from the states of $M$ to the Nerode quotient of its
language
that sends the state reached on each word $x$ to the class of $x$. -/
theorem unique_minimal_ofDFA [Finite State] (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) :
    ∃! φ : State ≃ M.accepts.NerodeQuotient, ∀ x, φ (M.eval x) = ⟦x⟧ := by
  have hr : M.accepts.IsRegular := ⟨State, Fintype.ofFinite State, M, rfl⟩
  simpa only [mtr_ofDFA_start] using
    unique_minimal (M := ofDFA M) M.accepts hr (isMinimalAutomaton_ofDFA_of_separated M hacc hsep)

/-- **Two identifications of the states with residuals agree.**
Let $M$ be an accessible DFA whose distinct states have distinct continuation languages. The
bijection
from the states of $M$ onto the left quotients of its language, sending each state to the language
accepted from it, equals the composite of any bijection $\varphi$ from the states to the Nerode
quotient
with $\varphi(\text{state reached on } x) = [x]$ for every word $x$, followed by the identification
of
the Nerode quotient with the left quotients. -/
theorem stateEquivResidualsOfSeparated_eq_trans (M : DFA Symbol State) (hacc : Accessible M)
    (hsep : StateSeparated M) (φ : State ≃ M.accepts.NerodeQuotient)
    (hφ : ∀ x, φ (M.eval x) = ⟦x⟧) :
    stateEquivResidualsOfSeparated M hacc hsep =
      φ.trans (nerodeQuotientEquivResidual M.accepts) := by
  refine Equiv.ext fun q => ?_
  obtain ⟨x, rfl⟩ := hacc q
  apply Subtype.ext
  change M.acceptsFrom (M.eval x) = (nerodeQuotientEquivResidual M.accepts (φ (M.eval x))).val
  rw [hφ]
  exact (Language.leftQuotient_accepts_apply M x).symm

end Cslib.Automata.DA.FinAcc
