/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.KOutRareDisconnection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The first disconnected two-out assignments -/

noncomputable section
open Finset Filter Topology
open MathlibExt.Probability.ScottishBook38Wanted MathlibExt.Probability.KOutRareDisconnection
namespace MathlibExtTest.KOutRareDisconnection

private abbrev Table := Fin 6 → Finset (Fin 6)
private def valid : Set Table := {c | ∀ i, (c i).card = 2 ∧ i ∉ c i}
private def disconnected : Set Table := {c | (∀ i, (c i).card = 2 ∧ i ∉ c i) ∧ ¬ KOutConnected 6 c}

-- Six vertices is the first possible failure. For each split into two triples
-- there is exactly one table: every row chooses the other two labels on its side.
example : KOutConnectedProb 2 3 = 1 ∧ KOutConnectedProb 2 4 = 1 ∧ KOutConnectedProb 2 5 = 1 :=
  ⟨connected_below_double 3 2 (by decide) (by decide),
    connected_below_double 4 2 (by decide) (by decide),
    connected_below_double 5 2 (by decide) (by decide)⟩

private lemma six : 1 - KOutConnectedProb 2 6 = 1 / 100000 := by
  have h := balanced_failure 2 6 (by decide)
  norm_num [Nat.choose] at h; exact h

example : valid.ncard = 1000000 ∧ disconnected.ncard = 10 := by
  have all : valid.ncard = 1000000 := by
    have h := table_count 6 2; norm_num [Nat.choose] at h; exact h
  have q := (failure_probability (by decide : 2 < 6)).trans six
  change (disconnected.ncard : ℝ) / valid.ncard = _ at q
  rw [all] at q
  refine ⟨all, ?_⟩; exact_mod_cast (by norm_num at q; linarith : (disconnected.ncard : ℝ) = 10)

-- The expected number of triangle components is twice the probability of failure.
example : expectedCuts 2 6 3 = 1 / 50000 ∧
    expectedCuts 2 6 3 = 2 * (1 - KOutConnectedProb 2 6) := by
  rw [expectedCuts_eq, six]; norm_num [Nat.choose]

-- Here the opposite side has four vertices, so the marked triangle no longer
-- has a second triangular side. Rows outside the triple each have three choices.
example (S : Finset (Fin 7)) (h : S.card = 3) :
    probability 2 7 (fun c ↦ Closed c S) = 1 / 2109375 := by
  rw [cut_probability, h]; norm_num [Nat.choose]

-- This is stricter than the qualitative Scottish Book theorem, on the very same observable.
example : Tendsto (fun n ↦ KOutConnectedProb 2 n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * (1 - KOutConnectedProb 2 n)) atTop
      (𝓝 (4 * Real.exp (-6) / 3)) := by
  refine ⟨k_out_connectivity_threshold.1 2 (by decide), ?_⟩
  have h := failure_equivalent 2 (by decide)
  norm_num [Nat.factorial] at h; convert h using 1; congr 1; ring

example : Tendsto (fun n ↦ probability 2 n (CliqueRemainder 2) / (1 - KOutConnectedProb 2 n))
    atTop (𝓝 1) := (conditional_clique 2 (by decide)).2

end MathlibExtTest.KOutRareDisconnection
