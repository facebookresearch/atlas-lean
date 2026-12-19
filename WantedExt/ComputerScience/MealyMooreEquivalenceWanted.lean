/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# State equivalence of Mealy and Moore machines

Source: J. E. Hopcroft and J. D. Ullman, _Introduction to Automata Theory, Languages, and
Computation_, Addison-Wesley, 1979, Section 2.7 (Theorems 2.6 and 2.7).
Source: D. Lee and M. Yannakakis, "Principles and methods of testing finite state
machines—a survey", _Proceedings of the IEEE_ 84(8):1090–1123, 1996, Section II,
doi:10.1109/5.533956.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Cslib.Automata.MealyMooreEquivalenceWanted

/-- **State equivalence of Mealy and Moore machines.** Over finite nonempty input and output
alphabets, every finite Moore machine has a Mealy machine on the same states with
`M.step q a = (N.step q a, N.out (N.step q a))`, `M.start = N.start`, and
`N.transduce w = N.out N.start :: M.transduce w` for all nonempty `w`; conversely, every finite
Mealy machine and initial output symbol `out0` have a Moore machine on `Q × Out` with
`N.step (q, ω) a = ((M.step q a).1, (M.step q a).2)`, `N.out (q, ω) = ω`,
`N.start = (M.start, out0)`, `Fintype.card (Q × Out) = Fintype.card Q * Fintype.card Out`, and
`N.transduce w = out0 :: M.transduce w` for all nonempty `w`.

Source: J. E. Hopcroft and J. D. Ullman, _Introduction to Automata Theory, Languages, and
Computation_, Addison-Wesley, 1979, Section 2.7 (Theorems 2.6 and 2.7);
D. Lee and M. Yannakakis, "Principles and methods of testing finite state machines—a survey",
_Proceedings of the IEEE_ 84(8):1090–1123, 1996, Section II. -/
public theorem_wanted mealy_moore_equivalence {In Out : Type*} [Fintype In] [Fintype Out]
    [Nonempty In] [Nonempty Out] :
    (∀ {Q : Type*} [Fintype Q] (N : MooreMachine Q In Out),
      ∃ M : MealyMachine Q In Out,
        (∀ (q : Q) (a : In), M.step q a = (N.step q a, N.out (N.step q a))) ∧
        M.start = N.start ∧
        ∀ (w : List In), w ≠ [] → N.transduce w = N.out N.start :: M.transduce w) ∧
    (∀ {Q : Type*} [Fintype Q] (M : MealyMachine Q In Out) (out0 : Out),
      ∃ N : MooreMachine (Q × Out) In Out,
        (∀ (q : Q) (ω : Out) (a : In),
          N.step (q, ω) a = ((M.step q a).1, (M.step q a).2)) ∧
        (∀ (q : Q) (ω : Out), N.out (q, ω) = ω) ∧
        N.start = (M.start, out0) ∧
        Fintype.card (Q × Out) = Fintype.card Q * Fintype.card Out ∧
        ∀ (w : List In), w ≠ [] → N.transduce w = out0 :: M.transduce w)

end Cslib.Automata.MealyMooreEquivalenceWanted
