/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Main

/-! Tests for the parsimonious counting Cook–Levin reduction and its uniqueness clauses. -/

namespace Cslib.Complexity.CountingCookLevinMainTests

open Cslib.Complexity.CountingCookLevin Cslib.Complexity.CountingCookLevin.Gen
  MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

/-- For every #P function and input, the reduction's output is the encoding of a formula with the
right number of satisfying assignments. -/
example (g : List Bool → ℕ) (hg : g ∈ Cslib.Complexity.Classes.SharpP) (x : List Bool) :
    ∃ red : List Bool → List Bool, ∃ φ V,
      red x = Cslib.Complexity.DenseSAT.encodeCNF φ ∧ satCount V φ = g x := by
  obtain ⟨red, -, h⟩ := exists_parsimonious_red g hg
  obtain ⟨φ, V, h1, -, -, h4⟩ := h x
  exact ⟨red, φ, V, h1, h4⟩

/-- The reduction is polynomial-time and every clause of its formula has one common length. -/
example (g : List Bool → ℕ) (hg : g ∈ Cslib.Complexity.Classes.SharpP) :
    ∃ red : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime red ∧
      ∀ x, ∃ φ V, red x = Cslib.Complexity.DenseSAT.encodeCNF φ ∧ ∀ c ∈ φ, c.length = V := by
  obtain ⟨red, hp, h⟩ := exists_parsimonious_red g hg
  exact ⟨red, hp, fun x => let ⟨φ, V, h1, _, h3, _⟩ := h x; ⟨φ, V, h1, h3⟩⟩

/-- A negative pair clause encodes as two negative slots around an empty slot. -/
example : Cslib.Complexity.DenseSAT.encodeClause (negPair 3 0 2) =
    [true, true, false, true, true, true, false, false] := by decide

/-- The machine's encoding of a negative pair clause agrees with the dense encoding. -/
example : Cslib.Complexity.DenseSAT.encodeClause (negPair 4 1 2) =
    MetaMathlibExt.TM2Program.rep [false, true] 1 ++
      (Cslib.Complexity.DenseSAT.encodeSlot (some false) ++
        (MetaMathlibExt.TM2Program.rep [false, true] 0 ++
          (Cslib.Complexity.DenseSAT.encodeSlot (some false) ++
            (MetaMathlibExt.TM2Program.rep [false, true] 1 ++ [false, false])))) :=
  encodeClause_negPair (by omega) (by omega)

end Cslib.Complexity.CountingCookLevinMainTests
