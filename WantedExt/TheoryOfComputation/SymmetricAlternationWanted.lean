/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

set_option autoImplicit false

namespace Cslib.SymmetricAlternationWanted

open Complexity
open MetaMathlibExt.BitstringEncoding

/-- Symmetric time with a fixed advice string `a n` shared by all inputs of length `n`.
The verifier receives `(advice, input, membership certificate, nonmembership certificate)`
in the canonical bitstring encoding. Its deterministic finite multi-stack machine halts
in at most `c₁ * T n + c₂` steps on every pair of certificates of exactly `T n` bits.
An honest certificate wins independently of the opposing certificate.

Sources: Russell and Sundaram, "Symmetric alternation captures BPP" (1998);
Canetti, "More on BPP and the polynomial-time hierarchy" (1996). -/
def S2TIMEWithAdvice (T : ℕ → ℕ) (a : ℕ → List Bool) : DecisionComplexityClass :=
  {L | ∃ V : List Bool × List Bool × List Bool × List Bool → Bool,
    (∃ M : _root_.Turing.TM2ComputableAux Bool Bool, ∃ c₁ c₂ : ℕ,
      ∀ (x : List Bool) (π₁ π₂ : Fin (T x.length) → Bool),
        ∃ cfg : M.tm.Cfg, cfg.l = none ∧
          cfg.stk M.tm.k₁ =
            [M.outputAlphabet.symm (V (a x.length, x, List.ofFn π₁, List.ofFn π₂))] ∧
          Nonempty (StateTransition.EvalsToInTime M.tm.step
            (_root_.Turing.initList M.tm
              ((bitEncode (a x.length, x, List.ofFn π₁, List.ofFn π₂)).map
                M.inputAlphabet.symm))
            (some cfg) (c₁ * T x.length + c₂))) ∧
    ∀ x : List Bool,
      (L x = true → ∃ π₁ : Fin (T x.length) → Bool,
        ∀ π₂ : Fin (T x.length) → Bool,
          V (a x.length, x, List.ofFn π₁, List.ofFn π₂) = true) ∧
      (L x = false → ∃ π₂ : Fin (T x.length) → Bool,
        ∀ π₁ : Fin (T x.length) → Bool,
          V (a x.length, x, List.ofFn π₁, List.ofFn π₂) = false)}

/-- `S₂TIME[T]`: symmetric time with no advice. -/
def S2TIME (T : ℕ → ℕ) : DecisionComplexityClass :=
  S2TIMEWithAdvice T (fun _ => [])

/-- `S₂P` is the union of `S₂TIME[n^k]` over natural exponents `k`. -/
def S2P : DecisionComplexityClass := ⋃ k : ℕ, S2TIME (fun n => n ^ k)

/-- `S₂E` is the union of `S₂TIME[2^(c n)]` over natural constants `c`. -/
def S2E : DecisionComplexityClass := ⋃ c : ℕ, S2TIME (fun n => 2 ^ (c * n))

/-- `S₂E/_1` permits one arbitrary advice bit per input length.
Source: Li, "Symmetric Exponential Time Requires Near-Maximum Circuit Size:
Simplified, Truly Uniform", STOC (2024), arXiv:2310.17762. -/
def S2EOneBitAdvice : DecisionComplexityClass :=
  ⋃ c : ℕ, ⋃ a : ℕ → Bool,
    S2TIMEWithAdvice (fun n => 2 ^ (c * n)) (fun n => [a n])

/-- Symmetric polynomial time is contained in the second existential and universal levels
of the polynomial hierarchy: `S₂P ⊆ Σ₂P ∩ Π₂P`.
The symmetric classes above use exact-length certificates and the same deterministic
verifier for both competing provers; `SigmaK` and `PiK` use their existing bounded-length
certificate definitions.

Sources: Alexander Russell and Ravi Sundaram, "Symmetric alternation captures BPP",
Computational Complexity 7 (1998); Ran Canetti, "More on BPP and the polynomial-time
hierarchy", Information Processing Letters 57 (1996); Zeyong Li, "Symmetric Exponential
Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", STOC (2024),
arXiv:2310.17762. -/
theorem_wanted s2p_subset_sigma2p_inter_pi2p_wanted :
  S2P ⊆ Complexity.Classes.SigmaK 2 ∩ Complexity.Classes.PiK 2

end Cslib.SymmetricAlternationWanted
