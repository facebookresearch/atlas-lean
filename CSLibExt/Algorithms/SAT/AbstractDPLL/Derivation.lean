/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.AbstractDPLL.Step
public import Mathlib.Logic.Relation

/-!
# Abstract DPLL derivations and final states

Runs start with the empty trail and the given clause set. Finality for Basic DPLL does
not depend on whether learning and restarting are enabled in the run.

## References

- Robert Nieuwenhuis, Albert Oliveras, Cesare Tinelli, *Solving SAT and SAT Modulo Theories:
  From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*, J. ACM 53(6),
  2006, 937–977, §§2.2 and 2.5.
  https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

/-- **Finite reachability in Abstract DPLL.** A state is reachable from an input clause set
when a finite (possibly empty) derivation for the chosen rule set goes from the input with an
empty trail to that state. -/
def Reachable (rules : RuleSet) (initial : Finset CNFClause) (state : State) : Prop :=
  Relation.ReflTransGen (Step rules) (.active Trail.empty initial) state

/-- **Trivial derivation.** The start state is reachable in every rule set without taking a
step. -/
theorem reachable_initial (rules : RuleSet) (initial : Finset CNFClause) :
    Reachable rules initial (.active Trail.empty initial) := Relation.ReflTransGen.refl

/-- **Extend a finite derivation.** A step from a reachable state gives another reachable
state in the same rule set. -/
theorem Reachable.tail {rules : RuleSet} {initial : Finset CNFClause} {state next : State}
    (h : Reachable rules initial state) (hstep : Step rules state next) :
    Reachable rules initial next := Relation.ReflTransGen.tail h hstep

/-- **Infinite Abstract DPLL derivation.** The first state has an empty trail and the input
clauses, and every consecutive pair in the sequence is a step in the chosen rule set. -/
def InfiniteDerivation (rules : RuleSet) (initial : Finset CNFClause)
    (states : Nat → State) : Prop :=
  states 0 = .active Trail.empty initial ∧ ∀ n, Step rules (states n) (states (n + 1))

/-- **Construct an infinite derivation.** Supply its initial state and a step between each
consecutive pair of states. -/
theorem InfiniteDerivation.of_steps {rules : RuleSet} {initial : Finset CNFClause}
    {states : Nat → State} (hstart : states 0 = .active Trail.empty initial)
    (hstep : ∀ n, Step rules (states n) (states (n + 1))) :
    InfiniteDerivation rules initial states := ⟨hstart, hstep⟩

/-- **Final state for Basic DPLL.** None of UnitPropagate, Decide, Fail, or Backjump can be
applied, irrespective of whether Learn, Forget, or Restart can apply. -/
def BasicFinal (state : State) : Prop :=
  ¬ ∃ next, Step .basic state next

/-- **Test for Basic DPLL finality.** A state is final for Basic DPLL exactly when every
candidate successor is ruled out by the basic transition relation. -/
theorem basicFinal_iff_forall_not_step {state : State} :
    BasicFinal state ↔ ∀ next, ¬ Step .basic state next := not_exists

end Cslib.Algorithms.SAT.AbstractDPLL
