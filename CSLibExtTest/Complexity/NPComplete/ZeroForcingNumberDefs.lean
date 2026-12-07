/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ZeroForcingNumberDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- The path `0 - 1 - 2`, bound `K`. -/
private abbrev path (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2)], K)

/-- Two vertices without an edge, bound `1`. -/
private abbrev apart : GraphColoringInstance := (2, [], 1)

example (i : GraphColoringInstance) :
    zeroForcingNumberDec (bitEncode i) = true ↔
      GraphColoring.WellFormed i ∧ ZeroForcingNumberFeasible i := by
  simp [zeroForcingNumberDec, bitDecode_bitEncode]

private theorem path_adj (a b : Fin 3) :
    (Graph (path 1)).Adj a b ↔ ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) := by
  fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One end of the path forces the whole path: `0` forces `1`, then `1` forces `2`. -/
private theorem path_forced : ∀ v, Forced (Graph (path 1)) {⟨0, by decide⟩} v := by
  have f0 : Forced (Graph (path 1)) {⟨0, by decide⟩} ⟨0, by decide⟩ := .init (by simp)
  have f1 : Forced (Graph (path 1)) {⟨0, by decide⟩} ⟨1, by decide⟩ :=
    .force f0 ((path_adj _ _).mpr (by decide)) fun w hw hne => by
      rw [path_adj] at hw; exact absurd (Fin.ext (by simp at hw ⊢; omega)) hne
  have f2 : Forced (Graph (path 1)) {⟨0, by decide⟩} ⟨2, by decide⟩ :=
    .force f1 ((path_adj _ _).mpr (by decide)) fun w hw hne => by
      rw [path_adj] at hw
      have : w = ⟨0, by decide⟩ := Fin.ext (by
        have := w.isLt; change _ < 3 at this; simp at hw hne ⊢; rw [Fin.ext_iff] at hne
        simp at hne; omega)
      exact this ▸ f0
  intro v
  fin_cases v
  exacts [f0, f1, f2]

/-- The middle of the path forces nothing: it has two neighbors that are not black. -/
private theorem middle_stuck (v : Fin 3) (h : Forced (Graph (path 1)) {⟨1, by decide⟩} v) :
    (v : ℕ) = 1 := by
  induction h with
  | init hv => simp at hv; simp [hv]
  | @force u v _ hadj _ ihu ihall =>
    rw [path_adj] at hadj
    have hv := v.isLt
    change _ < 3 at hv
    have := ihall ⟨2 - v, by omega⟩ ((path_adj _ _).mpr (by simp; omega))
      (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)
    simp at this
    omega

/-- Starting from the middle vertex alone, the end `0` never turns black. -/
example : ¬ Forced (Graph (path 1)) {⟨1, by decide⟩} ⟨0, by decide⟩ :=
  fun h => absurd (middle_stuck _ h) (by decide)

/-- Without edges nothing is forced, so every vertex must start black. -/
private theorem apart_forced (S : Finset (Fin 2)) (v : Fin 2) (h : Forced (Graph apart) S v) :
    v ∈ S := by
  induction h with
  | init hv => exact hv
  | force _ hadj _ _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

private theorem apart_infeasible : ¬ ZeroForcingNumberFeasible apart := by
  rintro ⟨S, hS, h⟩
  have : S = Finset.univ := Finset.eq_univ_of_forall fun v => apart_forced S v (h v)
  rw [this] at hS
  exact absurd hS (by decide)

/-- The decision problem accepts the encoding of the path with bound `1`. -/
example : zeroForcingNumberDec (bitEncode (path 1)) = true := by
  have hw : GraphColoring.WellFormed (path 1) := by unfold GraphColoring.WellFormed; decide
  simp [zeroForcingNumberDec, bitDecode_bitEncode, hw]
  exact ⟨{⟨0, by decide⟩}, (Finset.card_singleton _).le, path_forced⟩

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : GraphColoring.WellFormed apart ∧ zeroForcingNumberDec (bitEncode apart) = false := by
  refine ⟨by unfold GraphColoring.WellFormed; decide, ?_⟩
  simp [zeroForcingNumberDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: an edge listed in both orientations. -/
example : ¬ GraphColoring.WellFormed ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) := by
  unfold GraphColoring.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : zeroForcingNumberDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [zeroForcingNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber
