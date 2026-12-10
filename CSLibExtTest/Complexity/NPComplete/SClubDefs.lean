/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SClubDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.SClub

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two vertices joined by an edge, size bound `2`. -/
private abbrev edge : SClubInstance := (2, [(0, 1)], 2)

/-- Two vertices without an edge, size bound `2`. -/
private abbrev apart : SClubInstance := (2, [], 2)

example (s : ℕ) (i : SClubInstance) :
    sClubDec s (bitEncode i) = true ↔ WellFormed i ∧ SClubFeasible s i := by
  simp [sClubDec, bitDecode_bitEncode]

/-- Both ends of an edge form a `1`-club: the induced graph has diameter `1`. -/
private theorem edge_one_club : SClubFeasible 1 edge := by
  refine ⟨Finset.univ, le_rfl, SimpleGraph.ediam_le_iff.mpr fun u v => ?_⟩
  by_cases h : u = v
  · subst h; simp
  · refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
    rw [SimpleGraph.induce_adj]
    obtain ⟨⟨u, hu⟩, _⟩ := u
    obtain ⟨⟨v, hv⟩, _⟩ := v
    change u < 2 at hu
    change v < 2 at hv
    have : u ≠ v := fun e => h (by subst e; rfl)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    omega

/-- A single vertex is an `s`-club for every `s`, even `0`. -/
example : SClubFeasible 0 ((2, [], 1) : SClubInstance) :=
  ⟨{(⟨0, by decide⟩ : Fin 2)}, le_rfl, by
    have : Subsingleton (({⟨0, by decide⟩} : Finset (Fin 2)) : Set (Fin 2)) :=
      ⟨fun a b => Subtype.ext (by
        have ha := a.2; have hb := b.2
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        rw [ha, hb])⟩
    rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
    exact bot_le⟩

/-- Two vertices without an edge are at infinite distance: no `s`-club of size `2`. -/
private theorem apart_infeasible (s : ℕ) : ¬ SClubFeasible s apart := by
  rintro ⟨S, hS, hd⟩
  have hu : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm S.card_le_univ (by simpa using hS))
  subst hu
  have h01 := (SimpleGraph.edist_le_ediam (u := ⟨⟨0, by decide⟩, by simp⟩)
    (v := ⟨⟨1, by decide⟩, by simp⟩)).trans hd
  have hr : ((Graph apart).induce ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).Reachable
      ⟨⟨0, by decide⟩, by simp⟩ ⟨⟨1, by decide⟩, by simp⟩ :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) h01)
  obtain ⟨p⟩ := hr
  cases p with
  | cons h _ =>
    rw [SimpleGraph.induce_adj] at h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem with `s = 1` accepts the encoding of `edge`. -/
example : sClubDec 1 (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [sClubDec, bitDecode_bitEncode, hw, edge_one_club]

/-- With any `s` it rejects the encoding of the well-formed instance `apart`. -/
example (s : ℕ) : WellFormed apart ∧ sClubDec s (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [sClubDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: the size bound `0`, or an edge listed twice. -/
example : ¬ WellFormed ((2, [], 0) : SClubInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)], 1) : SClubInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (s : ℕ) : sClubDec s [true] = false := by
  have h : bitDecode (α := SClubInstance) [true] = none := rfl
  simp [sClubDec, h]

end MetaMathlibExt.Complexity.NPComplete.SClub
