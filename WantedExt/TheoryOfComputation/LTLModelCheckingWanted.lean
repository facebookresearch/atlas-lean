/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LTL model checking of finite labelled transition systems
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.LTL.Basic
public import Cslib.Computability.Automata.NA.Basic

@[expose] public section

namespace Cslib.LTLModelCheckingWanted

open Cslib.Automata.NA
open Cslib.Automata.ωAcceptor

/-!
# LTL model checking of finite labelled transition systems

A finite labelled transition system satisfies an LTL formula at a state iff
every infinite run from the state satisfies it. The automata-theoretic
decision procedure builds the Büchi automaton for the negated formula, takes
its product with the system, and checks the product for emptiness
(`Cslib.Automata.NA.Buchi.isEmptyB` decides Büchi emptiness). The statement
below pins the automaton down: its language is exactly the set of traces of
infinite runs from `s` that violate `φ` (the trace of a run is the
ω-word whose `k`-th letter is the set of atoms true at the `k`-th state).
The emptiness equivalence `ForallRuns ↔ language = ⊥` is then a consequence
of that language equality, not a bare existence claim: the automaton is the
product automaton, so it cannot be chosen post-hoc as the empty or the
universal automaton according to whether `ForallRuns` holds. The product
construction itself is not formalized here.
-/

/-- Source: M. Y. Vardi and P. Wolper, "An automata-theoretic approach to
automatic program verification", *Proceedings of LICS 1986*, 332-344 (product
of the system with the automaton for the negated formula, then emptiness). -/
public theorem_wanted ltl_model_checking_wanted :
    ∀ {State Label Atom : Type} [Finite State] (lts : Cslib.Semantics.LTS State Label)
      (valuation : State → Atom → Prop) (s : State) (φ : Cslib.LTL.Formula Atom),
      ∃ (P : Type) (_ : Finite P) (a : Buchi P (Set Atom)),
        language a =
          {w : Cslib.ωSequence (Set Atom) |
            ∃ run : ℕ → State, run 0 = s ∧ lts.OmegaRun run ∧
              (∀ k, w k = {x | valuation (run k) x}) ∧
              ¬ Cslib.LTL.Satisfies valuation run φ} ∧
        (Cslib.LTL.ForallRuns lts valuation s φ ↔ language a = ⊥)

end Cslib.LTLModelCheckingWanted
