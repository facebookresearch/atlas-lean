/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ProteinThreadingDefs

namespace MetaMathlibExt.Complexity.NPComplete.ProteinThreading

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ProteinThreadingInstance) :
    proteinThreadingDec (bitEncode i) = true ↔ WellFormed i ∧ ProteinThreadingFeasible i := by
  simp [proteinThreadingDec, bitDecode_bitEncode]

/-- One core segment with one vertex of label `0`, no edges, the sequence `[0]`, the vertex
score table `σv`, no edge or loop scores, and the bound `K`. -/
private abbrev one (σv : List ((ℕ × ℕ) × IntCode)) (K : IntCode) : ProteinThreadingInstance :=
  ([[0]], [], [0], σv, [], [], K)

/-- A key missing from a score table scores `0`. -/
example : tableScore ([] : List ((ℕ × ℕ) × IntCode)) (0, 0) = 0 ∧
    tableScore [((0, 0), ((2, 5) : IntCode))] (0, 0) = -3 := by
  unfold tableScore IntCode.val; decide

/-- The only threading of a one-vertex segment into a one-character sequence starts at `0`. -/
private theorem threading_one (σv : List ((ℕ × ℕ) × IntCode)) (K : IntCode) (t : List ℕ)
    (h : IsThreading (one σv K).1 (one σv K).2.2.1 t) : t = [0] := by
  obtain ⟨hl, -, hend⟩ := h
  match t, hl with
  | [x], _ =>
    change x + 1 ≤ 1 at hend
    have : x = 0 := by omega
    rw [this]

/-- With empty score tables the threading scores `0`. -/
private theorem free_zero : ProteinThreadingFeasible (one [] (0, 0)) :=
  ⟨[0], ⟨rfl, fun i hi => by simp at hi, by decide⟩, by
    unfold score tableScore segment threaded IntCode.val; decide⟩

/-- Threading character `0` into label `0` costs `1`, above the bound `0`. -/
private theorem costly : ¬ ProteinThreadingFeasible (one [((0, 0), (1, 0))] (0, 0)) := by
  rintro ⟨t, ht, hs⟩
  rw [threading_one _ _ t ht] at hs
  revert hs
  unfold score tableScore segment threaded IntCode.val
  decide

private theorem one_wellFormed (σv : List ((ℕ × ℕ) × IntCode))
    (h : σv = [] ∨ σv = [((0, 0), (1, 0))]) : WellFormed (one σv (0, 0)) := by
  rcases h with rfl | rfl <;> unfold WellFormed IsVertex <;> decide

/-- The decision problem accepts the free instance. -/
example : proteinThreadingDec (bitEncode (one [] (0, 0))) = true :=
  (dec_bitEncode _).2 ⟨one_wellFormed _ (Or.inl rfl), free_zero⟩

/-- It rejects the well-formed instance in which the only threading costs `1`. -/
example : WellFormed (one [((0, 0), (1, 0))] (0, 0)) ∧
    proteinThreadingDec (bitEncode (one [((0, 0), (1, 0))] (0, 0))) = false :=
  ⟨one_wellFormed _ (Or.inr rfl), by
    simp [proteinThreadingDec, bitDecode_bitEncode, costly]⟩

/-- Malformed: the character `20` is no amino acid, though the free threading still scores `0`. -/
example : ProteinThreadingFeasible ([[0]], [], [20], [], [], [], (0, 0)) ∧
    ¬ WellFormed (([[0]], [], [20], [], [], [], (0, 0)) : ProteinThreadingInstance) :=
  ⟨⟨[0], ⟨rfl, fun i hi => by simp at hi, by decide⟩, by
    unfold score tableScore segment threaded IntCode.val; decide⟩,
    by unfold WellFormed IsVertex; decide⟩

/-- Malformed: an empty core segment, or a loop edge. -/
example : ¬ WellFormed (([[]], [], [0], [], [], [], (0, 0)) : ProteinThreadingInstance) ∧
    ¬ WellFormed (([[0]], [((0, 0), (0, 0), 0)], [0], [], [], [], (0, 0)) :
      ProteinThreadingInstance) :=
  ⟨fun h => h.2.1 [] (by simp) rfl, fun h => (h.2.2.1 ((0, 0), (0, 0), 0) (by simp)).2.2 rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : proteinThreadingDec [true] = false := by
  have h : bitDecode (α := ProteinThreadingInstance) [true] = none := rfl
  simp [proteinThreadingDec, h]

end MetaMathlibExt.Complexity.NPComplete.ProteinThreading
