/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphGrundyNumberingInstance) :
    graphGrundyNumberingDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphGrundyNumberingFeasible i := by
  simp [graphGrundyNumberingDec, bitDecode_bitEncode]

/-- When `v` has the single out-neighbour `s`, the Grundy value of `v` is `0` exactly when that
of `s` is not. -/
private theorem grundy_single {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → ℕ} {v s : Fin n}
    (hs : ∀ u, G.Adj v u ↔ u = s) (h : IsLeast (f '' {u | G.Adj v u})ᶜ (f v)) :
    f v = 0 ↔ f s ≠ 0 := by
  have himg : f '' {u | G.Adj v u} = {f s} := by
    ext y
    simp [hs, eq_comm]
  rw [himg] at h
  constructor
  · intro h0 hs0
    exact h.1 (by simp [h0, hs0])
  · intro hne
    have := h.2 (show (0 : ℕ) ∈ ({f s} : Set ℕ)ᶜ by simpa [eq_comm] using hne)
    omega

/-- The value `m` is the least natural number outside the singleton `{k}` when `m` is `1` for
`k = 0` and `0` otherwise. -/
private theorem isLeast_compl_singleton (k : ℕ) :
    IsLeast ({k} : Set ℕ)ᶜ (if k = 0 then 1 else 0) := by
  refine ⟨?_, fun y hy => ?_⟩
  · split_ifs with h
    · simp [h]
    · simpa [eq_comm] using h
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    split_ifs with h <;> omega

/-- The arc `0 → 1`. -/
private abbrev arc : GraphGrundyNumberingInstance := (2, [(0, 1)])

/-- The sink `1` gets `0` and `0`, whose only out-neighbour has value `0`, gets `1`. -/
private theorem arc_feasible : GraphGrundyNumberingFeasible arc := by
  refine ⟨fun v => if v = 0 then 1 else 0, fun v => ?_⟩
  fin_cases v
  · have himg : (fun v : Fin 2 => if v = 0 then 1 else 0) '' {u | (Graph arc).Adj 0 u} = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Graph]
      constructor
      · rintro ⟨u, hu, rfl⟩
        fin_cases u <;> simp_all
      · rintro rfl
        exact ⟨1, by simp, by simp⟩
    simpa [himg] using isLeast_compl_singleton 0
  · have himg : (fun v : Fin 2 => if v = 0 then 1 else 0) '' {u | (Graph arc).Adj 1 u} = ∅ := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Graph, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, -⟩
      fin_cases u <;> simp_all
    refine ⟨by simp [himg], fun y _ => ?_⟩
    simp

/-- The arc `0 → 1` has a Grundy numbering: accepted. -/
example : graphGrundyNumberingDec (bitEncode arc) = true := by
  have hw : WellFormed arc := by unfold WellFormed; decide
  simp [graphGrundyNumberingDec, bitDecode_bitEncode, hw, arc_feasible]

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev dtri : GraphGrundyNumberingInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- An odd directed cycle has no Grundy numbering: going around it, the values alternate between
`0` and nonzero, which cannot close up after three steps. Well formed but rejected. -/
example : WellFormed dtri ∧ graphGrundyNumberingDec (bitEncode dtri) = false := by
  have h : ¬ GraphGrundyNumberingFeasible dtri := by
    rintro ⟨f, hf⟩
    have out : ∀ v u : Fin 3, (Graph dtri).Adj v u ↔ u = v + 1 := by
      intro v u
      simp only [Graph]
      fin_cases v <;> fin_cases u <;> decide
    have h0 := grundy_single ((out 0 ·)) (hf 0)
    have h1 := grundy_single ((out 1 ·)) (hf 1)
    have h2 := grundy_single ((out 2 ·)) (hf 2)
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
    by_cases a : f 0 = 0 <;> by_cases b : f 1 = 0 <;> by_cases c : f 2 = 0 <;> simp_all
  exact ⟨by unfold WellFormed; decide, by simp [graphGrundyNumberingDec, bitDecode_bitEncode, h]⟩

/-- An even directed cycle has one: on `0 → 1 → 0` the values `0` and `1` alternate. -/
example : GraphGrundyNumberingFeasible ((2, [(0, 1), (1, 0)]) : GraphGrundyNumberingInstance) := by
  refine ⟨fun v => if v = 0 then 0 else 1, fun v => ?_⟩
  have out : ∀ v u : Fin 2, (Graph ((2, [(0, 1), (1, 0)]) : GraphGrundyNumberingInstance)).Adj v u ↔
      u = v + 1 := by
    intro v u
    simp only [Graph]
    fin_cases v <;> fin_cases u <;> decide
  have himg : ∀ w : Fin 2, (fun v : Fin 2 => if v = 0 then 0 else 1) ''
      {u | (Graph ((2, [(0, 1), (1, 0)]) : GraphGrundyNumberingInstance)).Adj w u} =
        {if w + 1 = 0 then 0 else 1} := by
    intro w
    ext y
    simp [out, eq_comm]
  rw [himg]
  convert isLeast_compl_singleton _ using 1
  fin_cases v <;> rfl

/-- A loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)]) : GraphGrundyNumberingInstance) := by
  unfold WellFormed; decide

/-- A repeated arc is malformed, although the arc `0 → 1` still has its Grundy numbering. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)]) : GraphGrundyNumberingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphGrundyNumberingDec [true] = false := by
  have h : bitDecode (α := GraphGrundyNumberingInstance) [true] = none := rfl
  simp [graphGrundyNumberingDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphGrundyNumbering
