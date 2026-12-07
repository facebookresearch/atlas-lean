/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BinaryCsp
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to binary constraint satisfaction

The reduction theorem supplies one polynomial-time map accepting a satisfiable two-variable
CNF formula and rejecting both a contradictory two-variable formula and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.BinaryCsp

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.BinaryCsp

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      binaryCspDec (f (encodeCNF [[(0, true), (1, false)], [(1, true)]])) = true ∧
      binaryCspDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)], [(1, false)]])) =
        false ∧
      binaryCspDec (f [true]) = false := by
  obtain ⟨f, hf, hdec⟩ := satDec_polyManyOneRed_binaryCsp
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hdec]
    apply (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mpr
    refine ⟨fun _ => true, ?_⟩
    simp
  · rw [← hdec, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF _).mp h
    have h0 : v 0 = false := by simpa using hv [(0, false)] (by simp)
    have h1 : v 1 = false := by simpa using hv [(1, false)] (by simp)
    obtain ⟨x, b, hmem, hval⟩ := hv [(0, true), (1, true)] (by simp)
    simp only [List.mem_cons] at hmem
    rcases hmem with hmem | hmem <;> cases hmem <;> simp_all
  · rw [← hdec]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.BinaryCsp
