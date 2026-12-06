/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.OneCounterAutomaton

@[expose] public section

set_option autoImplicit false

namespace Cslib.OneCounterAutomatonWanted

open Cslib.Automata Cslib.Decidability

/-- **One-counter automata and one-counter nets.** Over finite alphabet `A` and
finite control states `Q`, `OneCounterAutomaton A Q` stores initial and exact final
configurations in `Q × ℕ`, a finite signed-update table, and a finite zero-test
table. Labels `some a` read `a`, and `none` is ε. An update by `z` from counter
`n` reaches natural counter `m` exactly when `m = n + z` in the integers; a
zero test is enabled only at zero and leaves the counter unchanged. Accepted
words are finite runs from the initial to the exact final configuration with
ε labels erased, including empty runs. A net has no zero tests, so its steps
are precisely those of a one-dimensional vector addition system with states.
The fresh-drain construction simulates acceptance at a designated final
control state with arbitrary counter and preserves the net condition.

Source: W. Czerwiński and S. Lasota, "Regular separability of one counter
automata", Logical Methods in Computer Science 15(2):20 (2019), Section 2;
arXiv:1701.02808v5, Section 2, definitions and "Other modes of acceptance".
https://doi.org/10.23638/LMCS-15(2:20)2019 -/
theorem_wanted oneCounterAutomaton_specification_wanted
    (A Q : Type*) [Finite A] [Finite Q] (M : OneCounterAutomaton A Q) :
    (∀ (q r : Q) (a : Option A) (n m : ℕ),
      M.toEpsilonNA.Tr (q, n) a (r, m) ↔
        (∃ z : ℤ, (q, a, r, z) ∈ M.updates ∧ (m : ℤ) = (n : ℤ) + z) ∨
          (q, a, r) ∈ M.zeroTests ∧ n = 0 ∧ m = 0) ∧
    (∀ w : List A,
      w ∈ Acceptor.language M.toEpsilonNA ↔
        ∃ as : List (Option A), as.reduceOption = w ∧
          M.toEpsilonNA.MTr M.initial as M.final) ∧
    (M.IsNet ↔ M.zeroTests = ∅) ∧
    (M.IsNet → ∀ (q r : Q) (a : Option A) (n m : ℕ),
      M.toEpsilonNA.Tr (q, n) a (r, m) ↔
        ∃ z : ℤ, (q, a, r, z) ∈ M.updates ∧ (m : ℤ) = (n : ℤ) + z) ∧
    (∀ F : Finset Q,
      (∀ w : List A,
        w ∈ Acceptor.language (M.withFinalStates F).toEpsilonNA ↔
          ∃ r ∈ F, ∃ (n : ℕ) (as : List (Option A)),
            as.reduceOption = w ∧ M.toEpsilonNA.MTr M.initial as (r, n)) ∧
      ((M.withFinalStates F).IsNet ↔ M.IsNet))

end Cslib.OneCounterAutomatonWanted
