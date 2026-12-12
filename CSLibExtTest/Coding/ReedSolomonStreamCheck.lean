/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonStreamCheck
import Mathlib.Data.Fin.VecNotation

/-!
# A false acceptance for a malformed ternary word

For the length-three code of constants, the word $(1,-1,0)$ has fingerprint $-b$ on seed $b$.
The seed zero accepts the word; the other eight seeds in the quadratic extension reject it.
The evaluation at seed one also exercises the singular geometric-ratio case.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open Cslib.CodingTheory.ReedSolomon Cslib.CodingTheory.ReedSolomon.StreamCheck Finset

namespace ReedSolomonStreamCheckTest

private abbrev F := ZMod 3
private abbrev K := FiniteField.Extension F 3 2
private noncomputable instance : Fintype K := Fintype.ofFinite K
private noncomputable instance : DecidableEq K := Classical.decEq K
private abbrev a : Fin 3 ≃ F := Equiv.refl _
private def y : Fin 3 → F := ![1, -1, 0]
private def stream : List (F × F) := [(0, 1), (1, -1), (2, 0)]

private lemma output (b : K) : fingerprint 2 b stream = -b := by
  simp [fingerprint, stream, geom_eq, sum_range_succ]

example : y ∉ code a 1 ∧ Fintype.card K = 9 ∧ #{b : K | fingerprint 2 b stream = 0} = 1 := by
  have hK : Fintype.card K = 9 := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card,
      ZMod.card]
    decide
  have hstream : (List.ofFn fun i ↦ (a i, y i)) = stream := by decide
  refine ⟨fun hy ↦ ?_, hK, ?_⟩
  · have h := (fingerprint_test (K := K) a (k := 1) (by decide) (by omega) y).1 hy 1
    rw [hstream] at h
    change fingerprint 2 1 stream = 0 at h
    simp [output] at h
  · have he : univ.filter (fun b : K ↦ fingerprint 2 b stream = 0) = {0} := by
      ext b
      simp [output]
    rw [he, card_singleton]

end ReedSolomonStreamCheckTest
