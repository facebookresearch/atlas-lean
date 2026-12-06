/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

@[expose] public section

namespace List

/-- A string attractor meets an occurrence of every nonempty contiguous substring.
Positions are zero-based: `k` corresponds to position `k + 1` in the source. An occurrence
`pre ++ s ++ suf = T` occupies the half-open interval
`[pre.length, pre.length + s.length)`. -/
def IsStringAttractor {α : Type*} (T : List α) (Γ : Finset (Fin T.length)) : Prop :=
  ∀ s : List α, s ≠ [] → s.IsInfix T →
    ∃ pre suf : List α, pre ++ s ++ suf = T ∧
      ∃ k ∈ Γ, pre.length ≤ k.val ∧ k.val < pre.length + s.length

/-- Every nonempty string has a minimum string attractor `Γ`. Its cardinality, denoted
`γ(T)`, lies between `1` and the string length and is at least the number of distinct
letters occurring in the string. The alphabet need not be finite.

Source: Dominik Kempa and Nicola Prezza, *At the Roots of Dictionary Compression:
String Attractors*, STOC (2018), <https://arxiv.org/abs/1710.10964>. -/
theorem_wanted exists_minimum_stringAttractor {α : Type*} (T : List α)
    (hT : 1 ≤ T.length) :
    ∃ Γ : Finset (Fin T.length), T.IsStringAttractor Γ ∧
      (∀ Δ : Finset (Fin T.length), T.IsStringAttractor Δ → Γ.card ≤ Δ.card) ∧
      1 ≤ Γ.card ∧ Γ.card ≤ T.length ∧
      ({a : α | a ∈ T} : Set α).ncard ≤ Γ.card

end List
