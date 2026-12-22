/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PrefixSamplingOnBipartiteSupportComponents
public meta import CSLibExt.Algorithms.Lean.Probability.PrefixSamplingOnBipartiteSupportComponents

import Mathlib.Tactic
open PairedPrefixes

example (a b c : ℕ) (row : a + b = 5) (other : c = 3) (col : a + c = 5) :
    a = 2 ∧ b = 3 ∧ ¬(4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) ∧ 5 / 4 + 3 / 4 = (1 : ℕ) := by omega

example : ¬ ∃ (L V : Bool → Option (Set Bool)), ∀ i j, (i = false ∨ j = false) ↔ L i = V j := by
  intro h
  have corner := (supportTest (fun i j : Bool => i = false ∨ j = false)).mp h
  obtain ⟨a,b,c,d,u,v,w,z,s,t⟩ := corner false true false true (by decide) (by decide) (by decide)
  have missing : ¬0 < d := fun pos => (by decide : ¬(true = false ∨ true = false)) (s pos)
  omega
