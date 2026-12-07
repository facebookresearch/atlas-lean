/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouseDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OrientalHouseInstance) :
    orientalHouseDec (bitEncode i) = true ↔ WellFormed i ∧ OrientalHouseFeasible i := by
  simp [orientalHouseDec, bitDecode_bitEncode]

/-- Two cells side by side in their own regions, `S = (0, 0)` and `F = (0, 1)`, with arrow `d`
on `F`. -/
private abbrev pair (d : ℕ) : OrientalHouseInstance := ((0, 0), (0, 1), [[(0, 0), (1, d)]])

/-- The cell `S` of `pair d`. -/
private def cS (d : ℕ) : Cell (pair d) := (⟨0, by show 0 < 1; decide⟩, ⟨0, by show 0 < 2; decide⟩)

/-- The cell `F` of `pair d`. -/
private def cF (d : ℕ) : Cell (pair d) := (⟨0, by show 0 < 1; decide⟩, ⟨1, by show 1 < 2; decide⟩)

/-- `S` and `F` are adjacent. -/
private theorem adj_SF (d : ℕ) : (Grid (pair d)).Adj (cS d) (cF d) := by
  simp [cS, cF, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

/-- A cell of `pair d` other than `S` is `F`. -/
private theorem eq_F (d : ℕ) (v : Cell (pair d)) (hv : v ≠ cS d) : v = cF d := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := v
  have ha' : a < 1 := ha
  have hb' : b < 2 := hb
  simp only [cS, cF, ne_eq, Prod.mk.injEq, Fin.mk.injEq] at hv ⊢
  omega

/-- The walk `S, F`. -/
private def walkSF (d : ℕ) : (Grid (pair d)).Walk (cS d) (cF d) := .cons (adj_SF d) .nil

/-- The walk `S, F` visits each of the two cells once. -/
private theorem walkSF_hamiltonian (d : ℕ) : (walkSF d).IsHamiltonian := by
  intro a
  change List.count a [cS d, cF d] = 1
  by_cases h : a = cS d
  · subst h
    simp [cS, cF]
  · rw [eq_F d a h]
    simp [cS, cF]

/-- Every Hamiltonian path from `S` to `F` in `pair d` is `S, F`. -/
private theorem support_eq (d : ℕ) (c : (Grid (pair d)).Walk (cS d) (cF d))
    (hc : c.IsHamiltonian) : c.support = [cS d, cF d] := by
  cases c with
  | @cons _ v _ h p =>
    have hv : v = cF d := eq_F d v fun e => (Grid (pair d)).ne_of_adj h e.symm
    subst hv
    cases p with
    | nil => rfl
    | cons h' p' =>
      have hcount := hc (cF d)
      have hmem := SimpleGraph.Walk.end_mem_tail_support (p := .cons h' p')
        (by simp)
      rw [SimpleGraph.Walk.support_cons, List.count_cons_of_ne (by simp [cS, cF]),
        SimpleGraph.Walk.support_cons, List.count_cons_self] at hcount
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hmem
      have := List.count_pos_iff.2 hmem
      omega

/-- With no arrow, the walk `S, F` solves `pair 0`. -/
private theorem pair_feasible : OrientalHouseFeasible (pair 0) := by
  have hzero : ∀ x : Cell (pair 0), (entry (pair 0) x).2 = 0 := by decide
  exact ⟨cS 0, cF 0, rfl, rfl, walkSF 0, walkSF_hamiltonian 0,
    fun t x _ hx => absurd (hzero x) hx⟩

/-- With the arrow left on `F`, the only path `S, F` enters `F` to the right. -/
private theorem left_not_feasible : ¬ OrientalHouseFeasible (pair 3) := by
  rintro ⟨s, f, hs, hf, c, hc, harrow⟩
  obtain rfl : s = cS 3 := Prod.ext (Fin.ext (congrArg Prod.fst hs))
    (Fin.ext (congrArg Prod.snd hs))
  obtain rfl : f = cF 3 := Prod.ext (Fin.ext (congrArg Prod.fst hf))
    (Fin.ext (congrArg Prod.snd hf))
  rw [support_eq 3 c hc] at harrow
  obtain ⟨a, b, ha, hb, hlt, hall, -, -, hstep⟩ := harrow 1 (cF 3) rfl (by decide)
  simp only [List.length_cons, List.length_nil] at hlt
  obtain rfl : b = 1 := by omega
  interval_cases a
  · exact absurd (hall 0 le_rfl (by omega)) (by decide)
  · rcases hstep with ⟨-, y, z, hy, hz, hm⟩ | ⟨y, z, -, hz, -⟩
    · simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
        List.getElem?_cons_succ] at hy hz
      subst hy hz
      simp [MovesInDirection, cS, cF, entry] at hm
    · simp at hz

/-- The decision problem accepts `pair 0`. -/
example : orientalHouseDec (bitEncode (pair 0)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed rows cols coords; decide, pair_feasible⟩

/-- It rejects `pair 3`, a well-formed instance whose arrow points against the only path. -/
example : WellFormed (pair 3) ∧ orientalHouseDec (bitEncode (pair 3)) = false :=
  ⟨by unfold WellFormed rows cols coords; decide, by
    simp [orientalHouseDec, bitDecode_bitEncode, left_not_feasible]⟩

/-- It rejects `S = F` on the one cell of a `1 × 1` grid: the empty path visits that cell once,
so the instance is feasible, and only the requirement `S ≠ F` rejects it. -/
example : OrientalHouseFeasible (((0, 0), (0, 0), [[(0, 0)]]) : OrientalHouseInstance) ∧
    orientalHouseDec (bitEncode (((0, 0), (0, 0), [[(0, 0)]]) : OrientalHouseInstance)) =
      false := by
  have hw : ¬ WellFormed (((0, 0), (0, 0), [[(0, 0)]]) : OrientalHouseInstance) := by
    unfold WellFormed rows cols coords; decide
  let s : Cell (((0, 0), (0, 0), [[(0, 0)]]) : OrientalHouseInstance) :=
    (⟨0, by decide⟩, ⟨0, by decide⟩)
  have hzero : ∀ x : Cell (((0, 0), (0, 0), [[(0, 0)]]) : OrientalHouseInstance),
      (entry _ x).2 = 0 := by decide
  refine ⟨⟨s, s, rfl, rfl, .nil, fun a => ?_, fun t x _ hx => absurd (hzero x) hx⟩, by
    simp [orientalHouseDec, bitDecode_bitEncode, hw]⟩
  · change List.count a [s] = 1
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := a
    obtain rfl : a1 = 0 := by have : a1 < 1 := ha1; omega
    obtain rfl : a2 = 0 := by have : a2 < 1 := ha2; omega
    simp [s]

/-- A lone continuation bit is a truncated instance encoding. -/
example : orientalHouseDec [true] = false := by
  have h : bitDecode (α := OrientalHouseInstance) [true] = none := rfl
  simp [orientalHouseDec, h]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
