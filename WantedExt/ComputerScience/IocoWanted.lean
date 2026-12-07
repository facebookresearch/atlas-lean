/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic

@[expose] public section

namespace Cslib.LTS.Ioco

/-- A labelled transition system with an initial state and disjoint input and output alphabets.
The label `none` denotes the internal action `τ`. -/
structure System (State Input Output : Type*) where
  /-- The underlying labelled transition system. -/
  lts : LTS State (Option (Input ⊕ Output))
  /-- The initial state. -/
  initial : State

/-- A state is quiescent exactly when it enables neither an internal action nor an output. -/
def Quiescent {State Input Output : Type*}
    (lts : LTS State (Option (Input ⊕ Output))) (q : State) : Prop :=
  ¬ lts.HasOutLabel q none ∧ ∀ b : Output, ¬ lts.HasOutLabel q (some (.inr b))

/-- The suspension system preserves the original transitions and adds a `δ` self-loop at
exactly the quiescent states. Its labels are `none` for `τ`, `some none` for `δ`, and
`some (some a)` for an input or output `a`. -/
def suspension {State Input Output : Type*}
    (lts : LTS State (Option (Input ⊕ Output))) :
    LTS State (Option (Option (Input ⊕ Output))) where
  Tr q label q' := match label with
    | none => lts.Tr q none q'
    | some none => q' = q ∧ Quiescent lts q
    | some (some a) => lts.Tr q (some a) q'

/-- The states reachable from the initial state along a suspension trace. Observable labels
are inputs, outputs, and `δ` (`none`); `SMTr` skips internal `τ` steps, including on an
empty trace, as witnessed by `mem_after_nil`. -/
def after {State Input Output : Type*} (s : System State Input Output)
    (σ : List (Option (Input ⊕ Output))) : Set State :=
  {q | (suspension s.lts).SMTr s.initial (σ.map some) q}

/-- The empty observation reaches exactly the internal closure of the initial state. -/
@[simp]
theorem mem_after_nil {State Input Output : Type*} (s : System State Input Output)
    (q : State) : q ∈ after s [] ↔ s.lts.τSTr s.initial q :=
  (LTS.sMTr_τSTr_iff (lts := suspension s.lts)).symm

/-- Suspension traces are exactly the observable traces with a nonempty reachable-state set. -/
def suspensionTraces {State Input Output : Type*} (s : System State Input Output) :
    Set (List (Option (Input ⊕ Output))) :=
  {σ | (after s σ).Nonempty}

/-- The outputs and quiescence observations enabled in a set of states; `none` denotes `δ`. -/
def out {State Input Output : Type*}
    (lts : LTS State (Option (Input ⊕ Output))) (Q : Set State) : Set (Option Output) :=
  {b | ∃ q ∈ Q, (suspension lts).HasOutLabel q (some (b.map Sum.inr))}

/-- An implementation is input-enabled when every input is possible, by a weak transition,
at every state reachable from its initial state. Reachability allows internal actions. -/
def InputEnabled {State Input Output : Type*} (s : System State Input Output) : Prop :=
  ∀ q : State, s.lts.CanReach s.initial q →
    ∀ a : Input, s.lts.saturate.HasOutLabel q (some (.inl a))

/-- **The ioco conformance relation.** For a common input alphabet `Input` and output alphabet
`Output`, this is the relation between input-enabled implementations `i` and specifications `s`
such that `i ioco s` if and only if, for every suspension trace `σ` of `s`,
`out(i after σ) ⊆ out(s after σ)`. Every input must be weakly enabled at every state reachable
from the implementation's initial state; unreachable states impose no requirement.
The specification need not be input-enabled, and the two systems may have different state types.

Suspension adds `δ` self-loops exactly where neither outputs nor internal actions are enabled.
The traces range over inputs, outputs, and `δ`; reachability uses weak transitions that skip `τ`,
including before and after observable actions and along the empty trace. `mem_after_nil`, using
`Cslib.LTS.sMTr_τSTr_iff`, identifies the empty-trace residual with the initial state's internal
closure. `out` collects outputs and `δ` from the resulting sets of states.

Source: J. Tretmans, "Model based testing with labelled transition systems", in
*Formal Methods and Testing*, LNCS 4949, Springer, 2008, Section 3.4, Definitions 8 and 9,
and Section 4.1, Definitions 11 and 12. -/
def_wanted ioco {ImplState SpecState Input Output : Type*} :
    {R : {i : System ImplState Input Output // InputEnabled i} →
        System SpecState Input Output → Prop //
      ∀ (i : {i : System ImplState Input Output // InputEnabled i})
        (s : System SpecState Input Output),
        R i s ↔ ∀ σ ∈ suspensionTraces s,
          out i.val.lts (after i.val σ) ⊆ out s.lts (after s σ)}

end Cslib.LTS.Ioco
