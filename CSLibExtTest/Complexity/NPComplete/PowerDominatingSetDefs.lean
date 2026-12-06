/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PowerDominatingSetDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2 - 3`, bound `K`. -/
private abbrev path (K : ℕ) : PowerDominatingSetInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

/-- Two vertices without an edge, bound `1`. -/
private abbrev apart : PowerDominatingSetInstance := (2, [], 1)

example (i : PowerDominatingSetInstance) :
    powerDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ PowerDominatingSetFeasible i := by
  simp [powerDominatingSetDec, bitDecode_bitEncode]

private theorem path_adj (a b : Fin 4) :
    (Graph (path 1)).Adj a b ↔ ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- From the end `0`: `0` is in `S`, its neighbor `1` is dominated, and propagation along the
path observes `2` and then `3`. -/
private theorem path_observed : ∀ v, Observed (Graph (path 1)) {⟨0, by decide⟩} v := by
  have o0 : Observed (Graph (path 1)) {⟨0, by decide⟩} ⟨0, by decide⟩ := .mem (by simp)
  have o1 : Observed (Graph (path 1)) {⟨0, by decide⟩} ⟨1, by decide⟩ :=
    .adj (s := ⟨0, by decide⟩) (by simp) ((path_adj _ _).mpr (by decide))
  have o2 : Observed (Graph (path 1)) {⟨0, by decide⟩} ⟨2, by decide⟩ :=
    .propagate o1 ((path_adj _ _).mpr (by decide)) fun w hw hne => by
      rw [path_adj] at hw
      have hne' : (w : ℕ) ≠ 2 := fun e => hne (Fin.ext e)
      have hlt := w.isLt
      change _ < 4 at hlt
      simp only at hw
      have : w = ⟨0, by decide⟩ := Fin.ext (by simp only; omega)
      exact this ▸ o0
  have o3 : Observed (Graph (path 1)) {⟨0, by decide⟩} ⟨3, by decide⟩ :=
    .propagate o2 ((path_adj _ _).mpr (by decide)) fun w hw hne => by
      rw [path_adj] at hw
      have hne' : (w : ℕ) ≠ 3 := fun e => hne (Fin.ext e)
      have hlt := w.isLt
      change _ < 4 at hlt
      simp only at hw
      have : w = ⟨1, by decide⟩ := Fin.ext (by simp only; omega)
      exact this ▸ o1
  intro v
  fin_cases v
  exacts [o0, o1, o2, o3]

/-- Without edges only the vertices of `S` are observed. -/
private theorem apart_observed (S : Finset (Fin 2)) (v : Fin 2) (h : Observed (Graph apart) S v) :
    v ∈ S := by
  induction h with
  | mem hv => exact hv
  | adj _ hadj => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj
  | propagate _ hadj _ _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

private theorem apart_infeasible : ¬ PowerDominatingSetFeasible apart := by
  rintro ⟨S, hS, h⟩
  have : S = Finset.univ := Finset.eq_univ_of_forall fun v => apart_observed S v (h v)
  rw [this] at hS
  exact absurd hS (by decide)

/-- The decision problem accepts the encoding of the path with bound `1`. -/
example : powerDominatingSetDec (bitEncode (path 1)) = true := by
  have hw : WellFormed (path 1) := by unfold WellFormed; decide
  simp [powerDominatingSetDec, bitDecode_bitEncode, hw]
  exact ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, path_observed⟩

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ powerDominatingSetDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [powerDominatingSetDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: the bound `0`, or a loop. -/
example : ¬ WellFormed ((2, [], 0) : PowerDominatingSetInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 1) : PowerDominatingSetInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : powerDominatingSetDec [true] = false := by
  have h : bitDecode (α := PowerDominatingSetInstance) [true] = none := rfl
  simp [powerDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet
