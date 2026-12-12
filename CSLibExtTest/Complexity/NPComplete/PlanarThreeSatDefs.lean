/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarThreeSatDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeSat

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : PlanarThreeSatInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : PlanarThreeSatInstance) :
    planarThreeSatDec (bitEncode i) = true ↔
      WellFormed i ∧ PlanarThreeSatFeasible i := by
  simp [planarThreeSatDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : PlanarThreeSatInstance)
    (h : ¬ WellFormed i) : planarThreeSatDec (bitEncode i) = false := by
  simp [planarThreeSatDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : planarThreeSatDec [true] = false := by
  have h : bitDecode (α := PlanarThreeSatInstance) [true] = none := rfl
  simp [planarThreeSatDec, h]

/-- One variable and the clause `(x₀)`. -/
private abbrev I : PlanarThreeSatInstance := (1, [[(0, true)]])

/-- Its incidence graph is a single edge between `x₀` and the clause. -/
example : (IncidenceGraph I).Adj (Sum.inl 0) (Sum.inr 0) := by
  simp [IncidenceGraph, SimpleGraph.fromRel_adj]

/-- A single edge has a straight-line drawing: the variable at `(0, 0)`, the clause at
`(1, 0)`. -/
private theorem planar_I : (IncidenceGraph I).IsPlanar := by
  have : Subsingleton (Fin I.2.length) := inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (Fin I.1) := inferInstanceAs (Subsingleton (Fin 1))
  refine Or.inr ⟨Sum.elim (fun _ => (0, 0)) (fun _ => (1, 0)), ?_, fun v w h => ?_, ?_⟩
  · rintro (a | a) (b | b) h <;> simp_all [Subsingleton.elim a b]
  · rcases v with v | v <;> rcases w with w | w <;> simp_all [Subsingleton.elim v w]
  · intro v w x y h1 h2 hne
    exfalso
    apply hne
    have key : ∀ a b : Fin I.1 ⊕ Fin I.2.length, a ≠ b →
        ({a, b} : Set (Fin I.1 ⊕ Fin I.2.length)) = {Sum.inl 0, Sum.inr 0} := by
      rintro (a | a) (b | b) hab <;>
        simp_all [Subsingleton.elim a 0, Subsingleton.elim b 0, Set.pair_comm]
    exact (key v w h1.ne).trans (key x y h2.ne).symm

/-- The planar formula `(x₀)` is satisfied by `x₀ = true`. -/
example : planarThreeSatDec (enc I) = true := by
  refine (accepts_encoding _).2 ⟨⟨by decide, planar_I⟩, [true], rfl, ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies
  decide

/-- With no variables and no clauses the graph has no vertices, which counts as planar. -/
example : WellFormed (0, []) := ⟨by decide, Or.inl (by simp)⟩

/-- A clause of four literals is malformed, so the instance is rejected. -/
example : planarThreeSatDec (enc (1, [[(0, true), (0, true), (0, true), (0, true)]])) = false :=
  rejects_malformed _ fun h => absurd h.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeSat
