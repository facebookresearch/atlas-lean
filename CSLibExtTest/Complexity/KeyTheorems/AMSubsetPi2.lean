/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.AMSubsetPi2
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure

/-! # Tests for AM containment in Pi₂ -/

namespace MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2

open Cslib.Complexity
open Cslib.Complexity.Classes
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private def startsWithOne (x : List Bool) : Bool := x.headD false

private def testVerifier (a : List Bool × List Bool × List Bool) : Bool :=
  startsWithOne a.1

private theorem testVerifier_polyTime : IsPolyTime testVerifier := by
  have hhead : IsPolyTime startsWithOne :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  apply polyFromRaw (((polyField true false).comp
    (show IsPolyTime unframeBits from polyBlocks _ _ _)).comp hhead)
  rintro ⟨x, r, w⟩
  change startsWithOne (unframeBits (field true false
    (delimit (bitEncode x) ++ bitEncode (r, w)))) = startsWithOne x
  simp [field_delimit, unframeBits_encode]

private theorem startsWithOne_mem_AM : startsWithOne ∈ AM := by
  refine ⟨1, 1, testVerifier, testVerifier_polyTime, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have h :
        {r : Fin ((1 : Polynomial ℕ).eval x.length) → Bool |
          ∃ w : List Bool, w.length ≤ (1 : Polynomial ℕ).eval x.length ∧
            testVerifier (x, List.ofFn r, w) = true} = Set.univ := by
      ext r
      simp [testVerifier, hx]
      exact ⟨[], by simp⟩
    rw [h]
    simp
  · intro hx
    have h :
        {r : Fin ((1 : Polynomial ℕ).eval x.length) → Bool |
          ∃ w : List Bool, w.length ≤ (1 : Polynomial ℕ).eval x.length ∧
            testVerifier (x, List.ofFn r, w) = true} = ∅ := by
      ext r
      simp [testVerifier, hx]
    rw [h]
    simp

example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List (List Bool) → Bool, IsPolyTime R ∧
    AltQuant (fun n => p.eval n) 2 false R [true, false] ∧
    ¬ AltQuant (fun n => p.eval n) 2 false R [false, true] := by
  obtain ⟨p, R, hR, h⟩ := am_subset_pi2 startsWithOne_mem_AM
  refine ⟨p, R, hR, (h [true, false]).mp rfl, fun hfalse => ?_⟩
  exact Bool.false_ne_true ((h [false, true]).mpr hfalse)

end MetaMathlibExt.Complexity.KeyTheorems.AMSubsetPi2
