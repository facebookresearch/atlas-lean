/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

set_option autoImplicit false

namespace Cslib.PseudorandomGeneratorWanted

open MetaMathlibExt.Complexity.NPComplete.CircuitSat

/-- A family mapping `ℓ(n)` seed bits to `n` output bits. -/
abbrev GeneratorFamily (ℓ : ℕ → ℕ) :=
  (n : ℕ) → (Fin (ℓ n) → Bool) → (Fin n → Bool)

/-- Acceptance probability on the uniform distribution over all `k`-bit strings,
including the singleton sample space when `k = 0`. -/
noncomputable def uniformAcceptance (k : ℕ) (test : (Fin k → Bool) → Bool) : ℝ :=
  (Set.ncard {x : Fin k → Bool | test x = true} : ℝ) / (2 : ℝ) ^ k

/-- One finite-alphabet deterministic multi-stack machine evaluates the entire
family on the canonical binary encoding of `(n, seed)`, with raw output bits,
in at most `A * 2 ^ (c * ℓ(n))` steps. The positive constants are shared by all
positive output lengths and all seeds. -/
def IsExponentialTime (ℓ : ℕ → ℕ) (G : GeneratorFamily ℓ) : Prop :=
  ∃ M : Turing.TM2ComputableAux Bool Bool,
    (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∃ A c : ℕ, 0 < A ∧ 0 < c ∧
      ∀ (n : ℕ) (_hn : 0 < n) (seed : Fin (ℓ n) → Bool),
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((MetaMathlibExt.BitstringEncoding.bitEncode (n, List.ofFn seed)).map
            M.inputAlphabet.symm)
          (some ((List.ofFn (G n seed)).map M.outputAlphabet.symm))
          (A * 2 ^ (c * ℓ n)))

/-- **Pseudorandom generators against circuits.** The first predicate in this
pair defines an `(s, ε)`-pseudorandom generator with seed length `ℓ`; the second
defines its derandomization refinement by additionally requiring uniform
computation in time `2^{O(ℓ(n))}`.

Lengths are positive, as in the usual complexity-theoretic convention;
requiring `ℓ(0) < 0` would make the definition empty. Zero-bit seeds are allowed.
Circuits use the existing well-formed CIRCUIT SAT representation: AND and OR
have fan-in two, NOT has fan-in one, and inputs and Boolean constants are
available. Size counts the listed gates, including listed input and constant
gates; input wires may also be referenced directly. The last gate is the
single output, so circuits must be nonempty. No uniformity restriction is
placed on distinguishers. Both probabilities sample the full Boolean cube
uniformly; the generated-output probability counts seeds, including repeated
outputs with their multiplicities. The time refinement uses one machine and
constants independent of `n` and the seed.

Sources: S. Vadhan, Pseudorandomness, Foundations and Trends in Theoretical
Computer Science 7(1–3), 2012,
https://people.seas.harvard.edu/~salil/pseudorandomness/;
S. Arora and B. Barak, Computational Complexity: A Modern Approach,
Cambridge University Press, 2009. -/
def_wanted pseudorandom_generator_against_circuits (ℓ s : ℕ → ℕ) (ε : ℕ → ℝ) :
  { predicates : (GeneratorFamily ℓ → Prop) × (GeneratorFamily ℓ → Prop) //
    (∀ G : GeneratorFamily ℓ, predicates.1 G ↔
      (∀ n : ℕ, 0 < n → ℓ n < n) ∧
      ∀ (n : ℕ) (_hn : 0 < n) (gates : List (ℕ × ℕ × ℕ)),
        WellFormed (n, gates) → gates ≠ [] → gates.length ≤ s n →
          |uniformAcceptance (ℓ n) (fun seed =>
              (EvalCircuit (List.ofFn (G n seed)) gates).getLast? == some true) -
            uniformAcceptance n (fun x =>
              (EvalCircuit (List.ofFn x) gates).getLast? == some true)| ≤ ε n) ∧
    (∀ G : GeneratorFamily ℓ, predicates.2 G ↔
      predicates.1 G ∧ IsExponentialTime ℓ G) }

end Cslib.PseudorandomGeneratorWanted
