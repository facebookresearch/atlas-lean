/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.IncorrectnessLogicSoundness

/-!
# Tests for the soundness of incorrectness logic

Derived triples are true: `error` reaches every state of its precondition with an error, the
error of the first command of a sequence propagates, and `skip; error` errors from every state.
-/

open IncorrectnessLogic

namespace CSLibExtTest.ComputerScience.IncorrectnessLogicSoundness

example (p : Assertion ℕ ℕ) : Valid p .error .er p :=
  derivable_sound p _ _ p (.errorEr p)

example (p : Assertion ℕ ℕ) (D : Command ℕ ℕ) : Valid p (.seq .error D) .er p :=
  derivable_sound p _ _ p (.seqEr (.errorEr p))

example (p : Assertion ℕ ℕ) : Valid p (.seq .skip .error) .er p :=
  derivable_sound p _ _ p (.seq (.skipOk p) (.errorEr p))

example (p : Assertion ℕ ℕ) (x : ℕ) : Valid p (.nondet x) .ok (existsVar x p) :=
  derivable_sound p _ _ _ (.nondetOk p x)

end CSLibExtTest.ComputerScience.IncorrectnessLogicSoundness
