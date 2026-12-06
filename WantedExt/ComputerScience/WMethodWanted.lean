/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.CharacterizationSet

/-! # Completeness of W-method test suites -/

public section

namespace Cslib.Automata.MealyMachine

universe u

/-- The test set `P · I^{≤k} · W`, using concatenation of input words. -/
def wMethodTestSuite {In : Type*} (P W : Finset (List In)) (k : ℕ) : Language In :=
  let access : Language In := {p : List In | p ∈ P}
  let middle : Language In := {v : List In | v.length ≤ k}
  let suffixes : Language In := {w : List In | w ∈ W}
  access * middle * suffixes

/-- **The W-method gives complete test suites.** Let `M` be a minimal deterministic,
completely specified Mealy machine with `n = Fintype.card State` states. Let `P` be a
finite state cover containing the empty word, and let `W` be a finite characterization
set containing the empty word. For `n ≤ m`, the test set `P · I^{≤m-n+1} · W` is
`m`-complete: every Mealy machine over the same input and output alphabets with at most
`m` states that agrees with `M` on these tests is equivalent to `M`.

State equivalence, machine agreement and machine equivalence use whole output words.
The test set is represented as a language; no finiteness of either alphabet is assumed.

Sources: Kocsis and Rot, *Complete test suites for automata in monoidal closed categories*,
arXiv:2411.13412v2, Definitions 2.2–2.4, Lemmas 2.5–2.6 and Corollary 2.7, with the
whole-output-word convention discussed in Section 5.1; Chow, *Testing software design
modeled by finite-state machines*, IEEE Transactions on Software Engineering SE-4(3),
178–187 (1978); Vasilevskii, *Failure diagnosis of automata*, Cybernetics 9(4),
653–665 (1973). -/
theorem_wanted wMethod_is_complete {State In Out : Type*} [Fintype State]
    (M : MealyMachine State In Out) (P W : Finset (List In)) (m : ℕ)
    (hminimal : ∀ q q' : State,
      (∀ x : List In, M.runOut q x = M.runOut q' x) → q = q')
    (hP_empty : [] ∈ P)
    (hP_access : ∀ q : State, ∃ p ∈ P, M.runState M.start p = q)
    (hW_empty : [] ∈ W)
    (hW_characterizes : ∀ q q' : State,
      (∀ w ∈ W, M.runOut q w = M.runOut q' w) →
        ∀ x : List In, M.runOut q x = M.runOut q' x)
    (hbound : Fintype.card State ≤ m) :
    ∀ (State' : Type u) [Fintype State'] (N : MealyMachine State' In Out)
      (hcard : Fintype.card State' ≤ m)
      (hagree : ∀ x ∈ wMethodTestSuite P W (m - Fintype.card State + 1),
        M.transduce x = N.transduce x),
      ∀ x : List In, M.transduce x = N.transduce x

end Cslib.Automata.MealyMachine
