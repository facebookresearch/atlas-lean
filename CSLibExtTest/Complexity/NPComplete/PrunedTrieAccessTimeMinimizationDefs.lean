/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrunedTrieAccessTimeMinimizationDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.PrunedTrieAccessTimeMinimization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PrunedTrieSpaceMinimization

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PrunedTrieSpaceMinimizationInstance) :
    prunedTrieAccessTimeMinimizationDec (bitEncode i) = true ↔
      WellFormed i ∧ PrunedTrieAccessTimeMinimizationFeasible i := by
  simp [prunedTrieAccessTimeMinimizationDec, bitDecode_bitEncode]

/-- Two elements and the functions `F`, bound `K`. -/
private abbrev two (F : List (List ℕ)) (K : ℕ) : PrunedTrieSpaceMinimizationInstance := (2, F, K)

/-- With `fs = ⟨[1, 2]⟩` each element is identified after one function. -/
private theorem access_one (f : List ℕ) (hf : value f 0 ≠ value f 1) (a : Fin 2) :
    IsAccessTime 2 [f] a 1 := by
  refine ⟨fun b hb => ?_, fun i hi => ?_⟩
  · simp only [prefixTuple, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      ne_eq, List.cons.injEq, and_true]
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  · by_contra h
    have h0 : i = 0 := by simp at h; omega
    subst h0
    exact hi (1 - a) (by fin_cases a <;> decide) rfl

/-- Every element of a two-element set needs at least one function: the empty tuple is shared. -/
private theorem access_pos (fs : List (List ℕ)) (a : Fin 2) (l : ℕ) (h : IsAccessTime 2 fs a l) :
    1 ≤ l := by
  by_contra hl
  have h0 : l = 0 := by omega
  subst h0
  exact h.1 (1 - a) (by fin_cases a <;> decide) rfl

/-- The separating function gives access times `1` and `1`, total `2`. -/
private theorem separate : PrunedTrieAccessTimeMinimizationFeasible (two [[1, 2]] 2) :=
  ⟨[[1, 2]], by decide, by unfold Distinguishes value; decide, fun _ => 1,
    access_one _ (by decide), by decide⟩

/-- Both access times are at least `1`, so their total exceeds `1`. -/
private theorem too_tight : ¬ PrunedTrieAccessTimeMinimizationFeasible (two [[1, 2]] 1) := by
  rintro ⟨fs, -, -, L, hL, hK⟩
  have := access_pos fs 0 (L 0) (hL 0)
  have := access_pos fs 1 (L 1) (hL 1)
  change ∑ a : Fin 2, L a ≤ 1 at hK
  rw [Fin.sum_univ_two] at hK
  omega

/-- A constant function cannot separate the two elements. -/
example : ¬ PrunedTrieAccessTimeMinimizationFeasible (two [[1, 1]] 9) := by
  rintro ⟨fs, hF, hd, -⟩
  obtain ⟨f, hf, hne⟩ := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have := hF f hf
  simp only [List.mem_singleton] at this
  subst this
  exact hne rfl

/-- The decision problem accepts `two [[1, 2]] 2`. -/
example : prunedTrieAccessTimeMinimizationDec (bitEncode (two [[1, 2]] 2)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, separate⟩

/-- It rejects the well-formed instance `two [[1, 2]] 1`. -/
example : WellFormed (two [[1, 2]] 1) ∧
    prunedTrieAccessTimeMinimizationDec (bitEncode (two [[1, 2]] 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [prunedTrieAccessTimeMinimizationDec, bitDecode_bitEncode, too_tight]

/-- Malformed: a value `0` in the function, which still separates the elements. -/
example : PrunedTrieAccessTimeMinimizationFeasible (two [[0, 2]] 2) ∧
    ¬ WellFormed (two [[0, 2]] 2) :=
  ⟨⟨[[0, 2]], by decide, by unfold Distinguishes value; decide, fun _ => 1,
    access_one _ (by decide), by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : prunedTrieAccessTimeMinimizationDec [true] = false := by
  have h : bitDecode (α := PrunedTrieSpaceMinimizationInstance) [true] = none := rfl
  simp [prunedTrieAccessTimeMinimizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrunedTrieAccessTimeMinimization
