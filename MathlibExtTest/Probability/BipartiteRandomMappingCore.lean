/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BipartiteRandomMappingCore
import Mathlib.Tactic.NormNum

/-! # Three left labels and four right labels -/

open Finset Function
open MathlibExt.Probability.BipartiteRandomMappingCore
namespace MathlibExtTest.BipartiteRandomMappingCore

private abbrev L := Fin 3
private abbrev R := Fin 4
private abbrev T := Draw L R

-- Compute with the two actual maps rather than draw a uniform permutation of one side.
private def core (p : T) (A : Finset L) (B : Finset R) :=
  (A.powerset.filter fun s ↦ (∀ x ∈ s, p.1 x ∈ B) ∧ s.image (p.2 ∘ p.1) = s).biUnion id

private lemma core_spec (p : T) (A : Finset L) (B : Finset R) : core p A B = leftCore p A B := by
  ext x; rw [mem_core_set]; simp only [core, mem_biUnion, mem_filter, id_eq]; aesop

private def connected (p : T) : Prop :=
  ¬ ∃ s : Finset L, s.Nonempty ∧ s ≠ univ ∧ ∀ x, p.2 (p.1 x) ∈ s ↔ x ∈ s

private instance (p : T) : Decidable (connected p) := by unfold connected; infer_instance
private lemma conn_spec (p : T) : connected p ↔ (graph p).Connected :=
  (connected_iff_no_cut p).symm
private def tally (k : ℕ) (b : Bool) :=
  (univ.filter fun p : T ↦ (core p univ univ).card = k ∧ decide (connected p) = b).card

example : Fintype.card T = 5184 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]; decide

-- 2592, 2160 and 432 pairs have one, two and three cyclic labels per side. In each
-- row the first count is connected; the second counts the remaining pairs.
example : (tally 1 true, tally 1 false) = (2592, 0) := by decide +kernel
example : (tally 2 true, tally 2 false) = (1080, 1080) := by decide +kernel
example : (tally 3 true, tally 3 false) = (144, 288) := by decide +kernel

-- Exactly half the map pairs have no directed cycle in a specified 2-by-3 rectangle.
example : (univ.filter fun p : T ↦ core p {0, 1} {0, 1, 2} = ∅).card = 2592 := by decide +kernel

-- Independent closed-form checks: survival at k=3, and weak connectivity.
example : probability (fun p : T ↦ 3 ≤ (leftCore p univ univ).card) = 432 / 5184 := by
  rw [core_tail (by decide) (by decide)]; norm_num [Nat.descFactorial]
example : probability (fun p : T ↦ (graph p).Connected) = 3816 / 5184 := by
  rw [connectivity_sum (by decide) (by decide)]; norm_num [sum_range_succ, Nat.descFactorial]

-- A mutual pair is a directed cycle in its singleton rectangle.
example : core ((fun _ ↦ 0), (fun _ ↦ 0)) {0} {0} = {0} := by decide +kernel

end MathlibExtTest.BipartiteRandomMappingCore
