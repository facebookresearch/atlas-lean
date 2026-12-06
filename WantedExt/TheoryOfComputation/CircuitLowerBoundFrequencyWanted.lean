/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.BooleanFunctions.CircuitLowerBoundFrequency
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

namespace Cslib.CircuitLowerBoundFrequencyWanted

open Cslib.Circuits Cslib.Complexity.BooleanFunctions MetaMathlibExt.ComplexityTheory

/-- **Infinitely-often versus almost-everywhere circuit lower bounds.** For a language
`L`, a class `𝒞` of one-output Boolean circuit families, and a pointwise size bound `s`,
almost-everywhere hardness means that each admissible family computes `L` at only
finitely many input lengths. Infinitely-often hardness means that each admissible
family fails to compute `L` at infinitely many input lengths. The former implies
the latter. A failure at length `n` means that some `n`-bit input receives the wrong
answer; the finite exceptional set may depend on the family. The signature,
Boolean interpretation, circuit class, and size measure are parameters.

Source: L. Chen, X. Lyu, and R. Williams, "Almost-everywhere circuit lower bounds
from non-trivial derandomization", FOCS 2020; ECCC TR20-150, introduction. -/
theorem_wanted circuit_lower_bound_frequency (σ : Signature)
    (I : Interpretation σ Bool) (𝒞 : Set ((n : ℕ) → Circuit σ n 1))
    (size : {n : ℕ} → Circuit σ n 1 → ℕ) (s : ℕ → ℕ) (L : DecisionProblem) :
    (AlmostEverywhereCircuitHard I 𝒞 size s L ↔
      ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
        Set.Finite {n : ℕ | (C n).Computes I (single fun x => L (List.ofFn x))}) ∧
    (InfinitelyOftenCircuitHard I 𝒞 size s L ↔
      ∀ C ∈ 𝒞, (∀ n, size (C n) ≤ s n) →
        Set.Infinite {n : ℕ | ¬ (C n).Computes I (single fun x => L (List.ofFn x))}) ∧
    (AlmostEverywhereCircuitHard I 𝒞 size s L →
      InfinitelyOftenCircuitHard I 𝒞 size s L)

end Cslib.CircuitLowerBoundFrequencyWanted
