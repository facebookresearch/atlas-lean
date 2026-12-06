/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.Combinatorics.WythoffTerminalPositionsIsFibonacciAutomaticKomakG
import Mathlib.Data.Set.Finite.Range

/-!
# Consequences of Fibonacci automaticity of the Komak sequence

The automaticity theorem gives a finite range and an automaton with distinct reachable states.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
  or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
  Proposition 6.
-/

namespace MathlibExtTest.Combinatorics.WythoffTerminalPositionsIsFibonacciAutomaticKomakG
open MetaMathlibExt
example : (Set.range komakG).Finite := by
  obtain ⟨Q, hQ, δ, q₀, τ, h⟩ := isFibonacciAutomatic_komakG
  let _ := hQ
  apply (Set.finite_range τ).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨(fibRep n).foldl δ q₀, (h n).symm⟩
example : ∃ (Q : Type) (_ : Finite Q) (_ : Nontrivial Q)
    (δ : Q → Bool → Q) (q₀ : Q) (τ : Q → ℕ),
    ∀ n, komakG n = τ ((fibRep n).foldl δ q₀) := by
  obtain ⟨Q, hQ, δ, q₀, τ, h⟩ := isFibonacciAutomatic_komakG
  have hr0 : fibRep 0 = [] := by decide
  have h0 : τ q₀ = 1 := by
    simpa [hr0, komakG_zero] using (h 0).symm
  have hr1 : fibRep 1 = [true] := by decide
  have h1 : τ (δ q₀ true) = 0 := by
    simpa [hr1, komakG_one] using (h 1).symm
  have hne : q₀ ≠ δ q₀ true := by
    intro he
    rw [he, h1] at h0
    contradiction
  exact ⟨Q, hQ, ⟨⟨q₀, δ q₀ true, hne⟩⟩, δ, q₀, τ, h⟩
end MathlibExtTest.Combinatorics.WythoffTerminalPositionsIsFibonacciAutomaticKomakG
