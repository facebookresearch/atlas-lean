/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.CTL.Basic
public import CSLibExt.Logics.LTL.ModelChecking
public import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic

/-!
# Kripke structures with initial states

A Kripke structure bundles a unit-labelled transition system, a set of initial states, and a
valuation. The transition system and valuation are the inputs to the existing CTL* semantics.
Finiteness is `Finite State`, not a field of the structure. Totality, infinite paths, and
initialized paths use `CTL.Serial`, `LTS.OmegaRun`, and `LTL.ModelChecking.IsRun`, respectively.
For a Boolean state vector, `KripkeStructure.ofFormulas` builds the structure by evaluating
propositional formulas on the state bits and on disjoint copies for the two ends of a transition.

## References

* Armin Biere, Alessandro Cimatti, Edmund Clarke, and Yunshan Zhu,
  *Symbolic Model Checking without BDDs*, TACAS 1999, LNCS 1579, Springer, pp. 193–207,
  §3, Definition 1 and the following paragraphs (Boolean encoding, totality and paths),
  and Definition 3 (the initial-state condition).
  https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf
-/

@[expose] public section

namespace Cslib

/-- **Kripke structure with initial states.** For a state type $S$ and an atomic proposition type
$AP$, this bundles a relation $T \subseteq S \times S$ (the transitions with the sole label `()`),
a set $I \subseteq S$ of initial states, and a valuation $L : S \to \mathcal{P}(AP)$.
Neither $S$ nor $I$ is required to be nonempty, and neither finiteness nor totality is imposed.
This is the tuple of Biere, Cimatti, Clarke, and Zhu, §3, Definition 1, without the finiteness
restriction. -/
structure KripkeStructure (State Atom : Type*) where
  /-- The state transition system, with `Unit` as the transition label type. -/
  lts : LTS State Unit
  /-- The set of initial states. -/
  initial : Set State
  /-- The set of atomic propositions true at each state. -/
  label : State → Atom → Prop

namespace KripkeStructure

variable {State Atom : Type*} (M : KripkeStructure State Atom)

/-- **Totality.** The transition system of a Kripke structure is serial exactly when each state
$s$ has a successor $t$ by the sole label `()`, whether or not $s$ is initial or reachable. -/
theorem serial_iff : CTL.Serial M.lts ↔ ∀ s, ∃ t, M.lts.Tr s () t := by
  constructor
  · intro h s
    obtain ⟨a, t, ht⟩ := h s
    cases a
    exact ⟨t, ht⟩
  · intro h s
    obtain ⟨t, ht⟩ := h s
    exact ⟨(), t, ht⟩

/-- **Infinite paths.** An infinite sequence is a path in the transition system exactly when
there is a unit-labelled transition from its $i$th to its $(i+1)$st state for every $i$. Its
first state need not be initial. -/
theorem omegaRun_iff (w : ℕ → State) :
    M.lts.OmegaRun w ↔ ∀ i, M.lts.Tr (w i) () (w (i + 1)) := by
  constructor
  · intro h i
    obtain ⟨a, ha⟩ := h i
    cases a
    exact ha
  · intro h i
    exact ⟨(), h i⟩

/-- **Initialized paths.** An initial infinite run is exactly an infinite path in the transition
system whose time-zero state belongs to the initial set. -/
theorem isRun_iff_initial_and_omegaRun (w : ωSequence State) :
    LTL.ModelChecking.IsRun M.lts M.initial w ↔ w 0 ∈ M.initial ∧ M.lts.OmegaRun w :=
  LTL.ModelChecking.isRun_iff M.lts M.initial w

open Std.Tactic.BVDecide

variable {n : ℕ} (init : BoolExpr (Fin n)) (step : BoolExpr (Fin n ⊕ Fin n))
  (holds : Atom → BoolExpr (Fin n))

/-- **Symbolic Kripke structure.** The states are $n$-bit vectors, including the single empty
vector when $n=0$. A state is initial when `init` evaluates to true on its bits, and an atom $p$
is true there when `holds p` evaluates to true on the same bits. A transition is present when
`step` evaluates to true with left variables assigned the current state's bits and right variables
assigned the successor state's bits. No totality condition is imposed on the formulas. This is
the Boolean encoding following Definition 1 in Biere, Cimatti, Clarke, and Zhu, §3. -/
def ofFormulas : KripkeStructure (Fin n → Bool) Atom where
  lts := ⟨fun s _ t => step.eval (Sum.elim s t) = true⟩
  initial := {s | init.eval s = true}
  label s p := (holds p).eval s = true

/-- **Symbolic initial states.** A vector is initial exactly when the initial-state formula
is true under that vector's assignment. -/
theorem mem_initial_ofFormulas_iff (s : Fin n → Bool) :
    s ∈ (ofFormulas init step holds).initial ↔ init.eval s = true := Iff.rfl

/-- **Symbolic transitions.** A source vector can step to a target vector exactly when the
transition formula is true with the source assignment on the left and the target on the right. -/
theorem tr_ofFormulas_iff (s t : Fin n → Bool) :
    (ofFormulas init step holds).lts.Tr s () t ↔ step.eval (Sum.elim s t) = true := Iff.rfl

/-- **Symbolic labels.** An atom labels a vector exactly when that atom's formula is true
under the vector's assignment. -/
theorem label_ofFormulas_iff (s : Fin n → Bool) (p : Atom) :
    (ofFormulas init step holds).label s p ↔ (holds p).eval s = true := Iff.rfl

end KripkeStructure
end Cslib
