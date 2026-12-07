/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-! # Bounded-probability and parity operators on complexity classes -/

@[expose] public section

namespace Cslib.BPParityOperatorsWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding

/-- **The bounded-probability and parity operators on language classes.**
For any class `C`, `BP C` consists of languages agreeing with a language in `C`
on an encoded input/randomness pair with probability at least `2/3`.
`Parity C` consists of languages whose membership is the oddness of the number
of accepting witnesses for a language in `C`, and `ParityP = Parity P`.
Randomness and witnesses have length exactly `p.eval x.length`, for a single
polynomial with natural-number coefficients fixed for each language.
The BP inequality counts agreement, including correct rejection, under the
uniform distribution on the `2 ^ (p.eval x.length)` random strings.

Sources: S. Toda, "PP is as hard as the polynomial-time hierarchy",
SIAM Journal on Computing 20(5) (1991), 865–877; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, Cambridge University Press, 2009. -/
theorem_wanted bp_parity_operators :
    ∃ (BP Parity : DecisionComplexityClass → DecisionComplexityClass)
      (ParityP : DecisionComplexityClass),
      (∀ (C : DecisionComplexityClass) (L : DecisionProblem),
        L ∈ BP C ↔ ∃ (A : DecisionProblem), A ∈ C ∧
          ∃ p : Polynomial ℕ, ∀ x : List Bool,
            3 * Set.ncard {r : Fin (p.eval x.length) → Bool |
              A (bitEncode (x, List.ofFn r)) = L x} ≥
                2 * 2 ^ (p.eval x.length)) ∧
      (∀ (C : DecisionComplexityClass) (L : DecisionProblem),
        L ∈ Parity C ↔ ∃ (A : DecisionProblem), A ∈ C ∧
          ∃ p : Polynomial ℕ, ∀ x : List Bool,
            L x = true ↔ Odd (Set.ncard {w : Fin (p.eval x.length) → Bool |
              A (bitEncode (x, List.ofFn w)) = true})) ∧
      ParityP = Parity P

end Cslib.BPParityOperatorsWanted
