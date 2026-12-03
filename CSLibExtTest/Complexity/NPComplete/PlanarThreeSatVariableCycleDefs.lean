/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarThreeSatVariableCycleDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeSatVariableCycle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PlanarThreeSat (PlanarThreeSatInstance PlanarThreeSatFeasible IncidenceGraph)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : PlanarThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : PlanarThreeSatInstance) :
    planarThreeSatVariableCycleDec (bitEncode i) = true ↔
      WellFormed i ∧ PlanarThreeSatFeasible i := by
  simp [planarThreeSatVariableCycleDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : PlanarThreeSatInstance)
    (h : ¬ WellFormed i) : planarThreeSatVariableCycleDec (bitEncode i) = false := by
  simp [planarThreeSatVariableCycleDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : planarThreeSatVariableCycleDec [true] = false := by
  have h : bitDecode (α := PlanarThreeSatInstance) [true] = none := rfl
  simp [planarThreeSatVariableCycleDec, h]

/-- Three variables and no clauses: the graph is the variable cycle, a triangle. -/
private abbrev I : PlanarThreeSatInstance := (3, [])

/-- The triangle drawn at `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
private def f : Fin I.1 ⊕ Fin I.2.length → ℝ × ℝ :=
  Sum.elim (fun v => if (v : ℕ) = 0 then (0, 0) else if (v : ℕ) = 1 then (1, 0) else (0, 1))
    (fun c => c.elim0)

private theorem f_injective : Function.Injective f := by
  rintro (a | a) (b | b) h
  · fin_cases a <;> fin_cases b <;> simp_all [f]
  all_goals exact (by assumption : Fin 0).elim0

/-- Without clauses the incidence graph has no edges, so the drawing is crossing-free. -/
private theorem incidence_planar : (IncidenceGraph I).IsPlanar :=
  Or.inr ⟨f, f_injective, fun _ _ h => f_injective.ne h.ne, fun _ _ _ _ h => by
    simp [IncidenceGraph] at h⟩

set_option maxHeartbeats 1000000 in
/-- Two different sides of the triangle meet only in their common corner. -/
private theorem cycle_planar : (VariableCycleGraph I).IsPlanar := by
  refine Or.inr ⟨f, f_injective, fun v w h => f_injective.ne h.ne, ?_⟩
  rintro (v | v) (w | w) (x | x) (y | y) h1 h2 hne p
    ⟨⟨t, ht0, ht1, hx1, hy1⟩, ⟨s, hs0, hs1, hx2, hy2⟩⟩
  all_goals try exact (by assumption : Fin 0).elim0
  fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y
  all_goals simp [VariableCycleGraph, IncidenceGraph, SimpleGraph.cycleGraph_adj,
    Set.pair_comm] at h1 h2 hne
  all_goals simp only [f, Sum.elim_inl] at hx1 hy1 hx2 hy2 ⊢
  all_goals norm_num at hx1 hy1 hx2 hy2 ⊢
  all_goals
    obtain ⟨px, py⟩ := p
    simp only at hx1 hy1 hx2 hy2
    simp only [Prod.mk.injEq]
    constructor
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩

/-- The empty formula over three variables, whose graph is the variable cycle, is accepted. -/
example : planarThreeSatVariableCycleDec (enc I) = true :=
  (accepts_encoding _).2 ⟨⟨⟨by decide, incidence_planar⟩, by decide, cycle_planar⟩,
    [false, false, false], rfl, by simp [CNF.Satisfies]⟩

/-- Fewer than three variables is malformed, so the instance is rejected. -/
example : planarThreeSatVariableCycleDec (enc (2, [])) = false :=
  rejects_malformed _ fun h => absurd h.2.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeSatVariableCycle
