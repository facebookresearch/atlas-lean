/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Yan's lower bound for complementing Büchi automata
-/
module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Analysis.Asymptotics.Theta

@[expose] public section

namespace Cslib.BuchiComplementLowerBoundWanted

open Cslib.Automata.NA
open Cslib.Automata.ωAcceptor

/-!
# Yan's lower bound for complementing Büchi automata

Let `C(n)` be the least number such that every nondeterministic Büchi automaton
with `n` states has a complement, recognizing `Σ^ω` minus its language, by a
Büchi automaton with at most `C(n)` states. The rank-based upper bounds (as in
`Cslib.BuchiComplementationWanted.buchi_complement_bounded_wanted`) show `C(n)`
is finite with `C(n) = 2^O(n log n)`; the statement below is Yan's matching
lower bound `C(n) ≥ L(n)` for `n > 1`, where `L(n) = Θ((0.76n)^n)`, witnessed
already over a seven-letter alphabet. Acceptance is the usual Büchi condition
(`Cslib.Automata.NA.Buchi.mem_language_iff`): a run is accepting when it visits
accepting states infinitely often.
-/

/-- **Yan's lower bound for complementing Büchi automata.** There is a
lower-bound function `L : ℕ → ℕ` with `L(n) = Θ((0.76n)^n)` such that, for
every `n > 1`, some nondeterministic Büchi automaton with `n` states over a
seven-letter alphabet needs at least `L(n)` states for its complement: every
Büchi automaton recognizing the complementary language has at least `L(n)`
states. In particular the least uniform complement size `C(n)` satisfies
`C(n) ≥ L(n)` for every `n > 1`.
Source: Q. Yan, "Lower bounds for complementation of `ω`-automata via the full
automata technique", *Logical Methods in Computer Science* 4(1), 2008,
arXiv:0802.1226: the abstract, Theorem 3.5 (reduction to full automata),
Theorem 4.7 and Theorem 4.9. -/
public theorem_wanted yan_buchi_complement_lower_bound_wanted :
    ∃ L : ℕ → ℕ,
      (fun n => (L n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ => (0.76 * (n : ℝ)) ^ n) ∧
        ∀ n : ℕ, 1 < n →
          ∃ a : Buchi (Fin n) (Fin 7),
            ∀ (m : ℕ) (b : Buchi (Fin m) (Fin 7)),
              language b = (language a)ᶜ → L n ≤ m

end Cslib.BuchiComplementLowerBoundWanted
