/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.TreeAutomata

/-!
# Muller, Rabin and Streett tree automata recognize the same sets

Using the tree automata of `CSLibExt.Logics.TreeAutomata`, the equality of the classes of sets of
infinite trees recognized by Muller, Rabin and Streett tree automata, and the equivalence of the
two acceptance conditions of parity tree automata, are registered here as a `theorem_wanted`.
-/

@[expose] public section

namespace Cslib.TreeAutomataWanted

open Cslib.Logic.S2S Cslib.Logic.TreeAutomata

/-- **Muller, Rabin and Streett tree automata recognize the same sets.** For every finite alphabet
`A`, a set of infinite binary trees over `A` is the language of a Muller tree automaton if and
only if it is the language of a Rabin tree automaton, and if and only if it is the language of a
Streett tree automaton. Moreover, for every parity (Rabin chain) tree automaton, a run is
successful by the chain condition if and only if, on every path, the least index of a state
occurring infinitely often is even.

Source: W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut
für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint
of the chapter in G. Rozenberg and A. Salomaa (eds.), Handbook of Formal
Languages, vol. 3, Springer, 1997; numbering of the preprint): Section 2.1
(infinite trees), Definition 6.1 (Muller tree automata), Definition 6.4 (Rabin
chain or parity tree automata) and the remarks after Definition 6.1. -/
public theorem_wanted muller_rabin_streett_tree_wanted :
    (∀ (A : Type*) [Finite A] (K : Set (Tree A)),
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (R : RabinTreeAutomaton Q A),
          R.language = K) ∧
      (IsRecognizable K ↔
        ∃ (Q : Type*) (_ : Finite Q) (S : StreettTreeAutomaton Q A),
          S.language = K)) ∧
    (∀ (Q A : Type*) [Finite Q] [Finite A]
      (P : ParityTreeAutomaton Q A) (ρ : Node → Q),
      P.IsSuccessful ρ ↔ P.IsIndexSuccessful ρ)

end Cslib.TreeAutomataWanted
