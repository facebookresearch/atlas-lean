/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.OptimalPropositionalProofSystems

/-! Tests for optimal and p-optimal propositional proof systems. -/

namespace CSLibExtTest.Logics.Propositional.OptimalPropositionalProofSystems

open MathlibExt.Logic.OptimalPropositionalProofSystemsWanted
open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity
open Cslib.Logic.LegacyPL (Proposition)

variable (Γ Δ : Type) [Fintype Γ] [Fintype Δ] [BitstringEncoding Γ] [BitstringEncoding Δ]
  (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ)

/-- Membership in the supplied third class is polynomial boundedness. -/
example (P : PropositionalProofSystem Γ e) :
    P ∈ (optimalAndPOptimalPropositionalProofSystems Γ Δ e).1.1.2.2 ↔
      P.toCookReckhowSystem.PolynomiallyBounded :=
  (optimalAndPOptimalPropositionalProofSystems Γ Δ e).2.2.2.1 P

/-- Membership in the supplied first class is simulation of every proof system. -/
example (P : PropositionalProofSystem Γ e) :
    P ∈ (optimalAndPOptimalPropositionalProofSystems Γ Δ e).1.1.1 ↔
      ∀ (Γ' : Type) [Fintype Γ'] [BitstringEncoding Γ']
        (Q : PropositionalProofSystem Γ' e), Simulates P Q :=
  (optimalAndPOptimalPropositionalProofSystems Γ Δ e).2.1 P

/-- A hard sequence consists of encoded tautologies. -/
example (P : PropositionalProofSystem Γ e) (φ : ℕ → List Δ)
    (h : (optimalAndPOptimalPropositionalProofSystems Γ Δ e).1.2 P φ) (n : ℕ) :
    φ n ∈ tautologyLanguage e :=
  (((optimalAndPOptimalPropositionalProofSystems Γ Δ e).2.2.2.2 P φ).1 h).1 n

end CSLibExtTest.Logics.Propositional.OptimalPropositionalProofSystems
