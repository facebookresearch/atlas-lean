/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSatDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open OneInThreeSat (OneInThreeSatInstance OneInThreeSatFeasible)
open PlanarThreeSat (IncidenceGraph)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : OneInThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : OneInThreeSatInstance) :
    planarPositiveOneInThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ OneInThreeSatFeasible i := by
  simp [planarPositiveOneInThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : OneInThreeSatInstance)
    (h : ¬ WellFormed i) : planarPositiveOneInThreeSatDec (bitEncode i) = false := by
  simp [planarPositiveOneInThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : planarPositiveOneInThreeSatDec [true] = false := by
  have h : bitDecode (α := OneInThreeSatInstance) [true] = none := rfl
  simp [planarPositiveOneInThreeSatDec, h]

/-- The positive clause `(x₀, x₁, x₁)`: its graph is the path `x₀ - C - x₁`. -/
private abbrev I : OneInThreeSatInstance := (2, [[(0, true), (1, true), (1, true)]])

/-- The path drawn with `x₀` at `(0, 0)`, `x₁` at `(2, 0)` and the clause at `(1, 1)`. -/
private def f : Fin I.1 ⊕ Fin I.2.length → ℝ × ℝ :=
  Sum.elim (fun v => if (v : ℕ) = 0 then (0, 0) else (2, 0)) (fun _ => (1, 1))

private theorem f_injective : Function.Injective f := by
  rintro (a | a) (b | b) h <;> fin_cases a <;> fin_cases b <;> simp_all [f]

set_option maxHeartbeats 1000000 in
/-- The two edges of the path meet only in the clause vertex. -/
private theorem planar_I : (IncidenceGraph I).IsPlanar := by
  refine Or.inr ⟨f, f_injective, fun v w h => f_injective.ne h.ne, ?_⟩
  rintro (v | v) (w | w) (x | x) (y | y) h1 h2 hne p
    ⟨⟨t, ht0, ht1, hx1, hy1⟩, ⟨s, hs0, hs1, hx2, hy2⟩⟩ <;>
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y
  all_goals simp [IncidenceGraph, Set.pair_comm] at h1 h2 hne
  all_goals simp only [f, Sum.elim_inl, Sum.elim_inr] at hx1 hy1 hx2 hy2 ⊢
  all_goals norm_num at hx1 hy1 hx2 hy2 ⊢
  all_goals
    obtain ⟨px, py⟩ := p
    simp only at hx1 hy1 hx2 hy2
    simp only [Prod.mk.injEq]
    constructor
    all_goals first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr ⟨by linarith, by linarith⟩

/-- `x₀ = true`, `x₁ = false` makes exactly the first literal true. -/
example : planarPositiveOneInThreeSatDec (enc I) = true :=
  (accepts_encoding _).2 ⟨⟨by
    unfold PositiveOneInThreeSat.WellFormed OneInThreeSat.WellFormed; decide, planar_I⟩,
    [true, false], rfl, by unfold CNFLiteral.Satisfies; decide⟩

/-- A negated literal is malformed here, so the instance is rejected. -/
example : planarPositiveOneInThreeSatDec (enc (2, [[(0, false), (1, true), (1, true)]])) = false :=
  rejects_malformed _ fun h => absurd h.1 (by
    unfold PositiveOneInThreeSat.WellFormed OneInThreeSat.WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat
