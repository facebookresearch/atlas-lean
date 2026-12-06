/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MagnetsDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.Magnets

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MagnetsInstance) :
    magnetsDec (bitEncode i) = true ↔ WellFormed i ∧ MagnetsFeasible i := by
  simp [magnetsDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MagnetsInstance

/-- Adjacency in a one-row grid: two squares of the row with neighbouring columns. -/
private theorem grid_adj (i : Inst) (a b : Fin i.2.1 × Fin i.1) :
    (Grid i).Adj a b ↔ (a.1 = b.1 ∧ ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2)) ∨
      (a.2 = b.2 ∧ ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1)) := by
  simp only [Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

/-- A `2 × 1` rectangle (width `2`, height `1`) covered by one domino; one `+` and one `-` in the
row, a `+` in column `0` and a `-` in column `1`. -/
private abbrev yes : MagnetsInstance := (2, 1, [((0, 0), (0, 1))], [(1, 1)], [(1, 0), (0, 1)])

/-- The same domino with two `+` in the row. -/
private abbrev no : MagnetsInstance := (2, 1, [((0, 0), (0, 1))], [(2, 0)], [(1, 0), (1, 0)])

/-- The domino is a pair of adjacent squares covering the rectangle. -/
private theorem domino_wellFormed (R C : List (ℕ × ℕ)) (hR : R.length = 1) (hC : C.length = 2) :
    WellFormed (2, 1, [((0, 0), (0, 1))], R, C) := by
  refine ⟨hR, hC, ?_, by dsimp only; decide⟩
  intro d hd
  simp only [List.mem_singleton] at hd
  subst hd
  exact ⟨(0, 0), (0, 1), rfl, rfl, (grid_adj _ _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩)⟩

/-- `+` on the left square and `-` on the right satisfy every rule. -/
private theorem yes_feasible : MagnetsFeasible yes := by
  refine ⟨fun a => if (a.2 : ℕ) = 0 then 1 else -1, ?_, ?_, by decide, by decide⟩
  · intro d hd a b ha hb
    simp only [List.mem_singleton] at hd
    subst hd
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := a
    obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := b
    simp only [toNatPair, Prod.mk.injEq] at ha hb
    obtain ⟨-, rfl⟩ := ha
    obtain ⟨-, rfl⟩ := hb
    simp
  · intro a b h
    right
    rw [grid_adj] at h
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := a
    obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := b
    change a1 < 1 at ha1
    change b1 < 1 at hb1
    change a2 < 2 at ha2
    change b2 < 2 at hb2
    simp only [Fin.mk.injEq] at h
    interval_cases a2 <;> interval_cases b2 <;> first | omega | simp_all

/-- The decision problem accepts `yes`. -/
example : magnetsDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨domino_wellFormed _ _ rfl rfl, yes_feasible⟩

/-- Two `+` in the row put `+` on both squares of the domino, whose values must cancel. -/
private theorem no_infeasible : ¬ MagnetsFeasible no := by
  rintro ⟨v, hdom, -, hrow, -⟩
  have hsum := hdom _ (List.mem_singleton_self _) (⟨0, by decide⟩, ⟨0, by decide⟩)
    (⟨0, by decide⟩, ⟨1, by decide⟩) rfl rfl
  have hc := (hrow ⟨0, by decide⟩).1
  have hall : (Finset.univ.filter fun c => v (⟨0, by decide⟩, c) = 1) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hc]; rfl)
  have h0 : v (⟨0, by decide⟩, ⟨0, by decide⟩) = 1 := by
    have := Finset.ext_iff.1 hall ⟨0, by decide⟩
    simpa using this
  have h1 : v (⟨0, by decide⟩, ⟨1, by decide⟩) = 1 := by
    have := Finset.ext_iff.1 hall ⟨1, by decide⟩
    simpa using this
  rw [h0, h1] at hsum
  exact absurd hsum (by decide)

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ magnetsDec (bitEncode no) = false :=
  ⟨domino_wellFormed _ _ rfl rfl, by simp [magnetsDec, bitDecode_bitEncode, no_infeasible]⟩

/-- Missing counts read as `(0, 0)` and missing dominoes leave the squares unconstrained: with no
dominoes and no row counts the all-blank assignment satisfies every rule, but the rectangle is
not subdivided and the row counts are missing, so the instance is malformed. -/
example : MagnetsFeasible ((2, 1, [], [], [(0, 0), (0, 0)]) : Inst) ∧
    magnetsDec (bitEncode ((2, 1, [], [], [(0, 0), (0, 0)]) : Inst)) = false := by
  have hw : ¬ WellFormed ((2, 1, [], [], [(0, 0), (0, 0)]) : Inst) :=
    fun h => absurd h.1 (by decide)
  refine ⟨⟨fun _ => 0, fun d hd => by simp at hd, fun _ _ _ => Or.inl ⟨rfl, rfl⟩, by decide,
    by decide⟩, by simp [magnetsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : magnetsDec [true] = false := by
  have h : bitDecode (α := MagnetsInstance) [true] = none := rfl
  simp [magnetsDec, h]

end MetaMathlibExt.Complexity.NPComplete.Magnets
