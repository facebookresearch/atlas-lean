/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ExpanderCodeDistance
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

open Cslib.CodingTheory

namespace ExpanderCodeDistanceTest

private def left : Finset (Fin 3) := {0, 1}
private def right : Finset (Fin 3) := {2}

-- Two left vertices constrained by the same right check form the repetition code.
private def graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v => u < 2 ∧ v = 2

private instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u < 2 ∧ v = 2) ∨ (v < 2 ∧ u = 2))))

private def pair : ↥left → ZMod 2 := fun _ => 1
private def single : ↥left → ZMod 2 := fun u => if (u : Fin 3) = 0 then 1 else 0

private theorem pair_mem : pair ∈ expanderCode graph left right := by
  rw [mem_expanderCode_iff]
  decide +kernel

example : single ∉ expanderCode graph left right := by
  rw [mem_expanderCode_iff]
  decide +kernel

-- The test is sharp: one selected left vertex gives a unique neighbor, both do not.
private theorem small_unique : ∀ S : Finset (Fin 3), S ⊆ left → S.Nonempty → S.card ≤ 1 →
    ∃ v ∈ right, (S.bipartiteBelow graph.Adj v).card = 1 := by
  decide +kernel

example : ¬∃ v ∈ right, (left.bipartiteBelow graph.Adj v).card = 1 := by
  decide +kernel

example : 1 < (expanderCode graph left right).minDist := by
  have h := expanderCode_minDist_gt_of_uniqueNeighbor graph left right (k := 1) (by norm_num)
    (fun S hS hne hc => small_unique S hS hne (by exact_mod_cast hc))
  simpa using h

example : (expanderCode graph left right).minDist ≤ 2 := by
  rw [LinearCode.minDist_eq_minWeight]
  have hp : pair ≠ 0 := by decide +kernel
  have hw : hammingNorm pair = 2 := by decide +kernel
  simpa [hw] using LinearCode.minWeight_le pair_mem hp

example : 1 < (expanderCode graph left right).minDist := by
  have hb : graph.IsBipartiteWith (left : Set (Fin 3)) (right : Set (Fin 3)) := by
    constructor
    · rw [Set.disjoint_left]
      have h : ∀ u : Fin 3, u ∈ left → u ∉ right := by decide +kernel
      exact fun {_} hu => h _ hu
    · have h : ∀ u v : Fin 3, graph.Adj u v →
          u ∈ left ∧ v ∈ right ∨ u ∈ right ∧ v ∈ left := by decide +kernel
      exact fun {_ _} hv => h _ _ hv
  have hd : ∀ u ∈ left, graph.degree u = 1 := by decide +kernel
  have hn : left.card = 2 := by decide +kernel
  have hN : ∀ S : Finset (Fin 3), S ⊆ left → S.card = 1 →
      (right.filter (fun v => 0 < (S.bipartiteBelow graph.Adj v).card)).card = 1 := by
    decide +kernel
  have h := expanderCode_minDist_gt_of_expansion graph left right hb 1 hd
    (α := 1 / 2) (by norm_num) (fun S hSL hne hs => by
      norm_num [hn] at hs
      have hcard : S.card = 1 := le_antisymm (by exact_mod_cast hs)
        (Finset.card_pos.mpr hne)
      rw [hcard, hN S hSL hcard]
      norm_num)
  simpa [hn] using h

end ExpanderCodeDistanceTest
