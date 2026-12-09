/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PellNumberSequence

/-!
# Initial values and recurrence of the Pell numbers

The Pell numbers start with $0$ and $1$ and satisfy $P_{n+2} = 2P_{n+1} + P_n$.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, p. 1, Section 1.
  https://math.colgate.edu/~integers/z97/z97.pdf
* The recurrence lemma was previously private (`pRec`) in
  `MathlibExt.NumberTheory.PellLucasDiophantinePellLucasSequenceIsSquareIff`.
-/

namespace MetaMathlibExt

/-- **Initial Pell numbers.** The zeroth and first Pell numbers are $0$ and $1$, respectively. -/
public theorem pellNumber_initial : pellNumber 0 = 0 ∧ pellNumber 1 = 1 := ⟨rfl, rfl⟩

/-- **Pell recurrence.** For every natural number $n$, $P_{n+2} = 2P_{n+1} + P_n$. -/
public theorem pellNumber_succ_succ (n : ℕ) :
    pellNumber (n + 2) = 2 * pellNumber (n + 1) + pellNumber n := rfl

end MetaMathlibExt
