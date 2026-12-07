/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Cslib.Computability.Circuit.Basic

/-!
# Near-maximum circuit complexity in the third exponential level

The Miltersen–Vinodchandran–Watanabe lower bound, using exponential padding
for oracle time and CSLib's full binary Boolean circuit basis.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.DeltaThreeECircuitLowerBoundWanted

open Complexity.Classes
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Circuits

/-- Deterministic exponential time with a Boolean oracle, expressed by exponential
padding: one polynomial-time oracle language agrees with the original language on
inputs encoded together with `2 ^ (c * |x|)` padding bits, for a fixed constant `c`.
The self-delimiting pair encoding is the existing canonical bitstring encoding.
Polynomial time in this padded length is `2 ^ O(|x|)` time in the original length.
Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 2009,
Chapter 3 (padding) and Chapter 5 (oracle machines). -/
def EWithOracle (O : DecisionProblem) : DecisionComplexityClass :=
  {L | ∃ c : ℕ, ∃ K ∈ PWithOracle O,
    ∀ x : List Bool,
      K (bitEncode (x, List.replicate (2 ^ (c * x.length)) false)) = L x}

/-- **Miltersen–Vinodchandran–Watanabe:** `Δ₃E = E^(Σ₂P)` contains one language
whose length-`n` slice, for every sufficiently large `n`, has no Boolean circuit
with at most `⌊2 ^ n / n⌋` operation gates. Circuits have one output and use the
full binary Boolean basis, with constants allowed; input and output wires are
not counted as gates. The `Π₂P` oracle below is equivalent to a `Σ₂P` oracle
by complementing oracle answers. Exponential oracle time uses the padding
characterization in `EWithOracle`.
Sources: Peter Bro Miltersen, N. V. Vinodchandran and Osamu Watanabe,
"Super-polynomial versus half-exponential circuit size in the exponential
hierarchy", COCOON (1999); Lijie Chen, Shuichi Hirahara and Hanlin Ren,
"Symmetric Exponential Time Requires Near-Maximum Circuit Size", STOC (2024),
arXiv:2309.12912. -/
theorem_wanted delta3E_circuit_lower_bound :
  ∃ L : DecisionProblem,
    (∃ O ∈ PiK 2, L ∈ EWithOracle O) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ C : Circuit (fullSignature 2 Bool) n 1,
        C.size ≤ 2 ^ n / n →
          ∃ x : Fin n → Bool,
            C.eval fullInterpretation x 0 ≠ L (List.ofFn x)

end Cslib.DeltaThreeECircuitLowerBoundWanted
