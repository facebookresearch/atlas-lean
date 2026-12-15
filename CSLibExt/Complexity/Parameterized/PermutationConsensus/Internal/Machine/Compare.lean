/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.ParseCnf
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor

/-! # Comparing lengths with the pairwise exclusive or -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.Machine

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

theorem polyZipXor {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime (fun x => List.zipWith xor (A x) (B x)) :=
  (VerifierPoly.polyPairGen hA hB).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor

/-- The last bit of a string, false for the empty string. -/
def lastBit : List Bool → List Bool :=
  scan (fun (_ : Bool) (b : Bool) => (b, [])) (fun q => [q]) false

theorem polyLastBit : IsPolyTime lastBit := polyScan _ _ _

theorem lastBit_eq (l : List Bool) : lastBit l = [l.getLast?.getD false] := by
  have : ∀ (q : Bool) (l : List Bool),
      scan (fun (_ : Bool) (b : Bool) => (b, ([] : List Bool))) (fun q => [q]) q l =
        [l.getLast?.getD q] := by
    intro q l
    induction l generalizing q with
    | nil => rfl
    | cons b l ih => rw [scan, List.nil_append, ih]; cases l <;> simp [List.getLast?_cons]
  exact this false l

/-- The all-ones string of the length of the input. -/
def onesOf : List Bool → List Bool := repBits 1 true

theorem polyOnesOf : IsPolyTime onesOf := polyRepBits 1 true

theorem onesOf_eq (l : List Bool) : onesOf l = List.replicate l.length true := by
  simp [onesOf, repBits_eq]

/-- A flag telling whether `|a| > |b|`. -/
def gtOf (A B : List Bool → List Bool) (x : List Bool) : List Bool :=
  lastBit (List.zipWith xor (onesOf (A x)) (onesOf (B x) ++ [false]))

theorem polyGtOf {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime (gtOf A B) := by
  unfold gtOf
  exact (polyZipXor (hA.comp polyOnesOf) (polyAppend (hB.comp polyOnesOf) (polyConst [false]))).comp
    polyLastBit

theorem zip_ones (α β : ℕ) :
    List.zipWith xor (List.replicate α true) (List.replicate β true ++ [false]) =
      if α ≤ β then List.replicate α false else List.replicate β false ++ [true] := by
  induction α generalizing β with
  | zero => simp
  | succ α ih =>
    cases β with
    | zero => simp [List.replicate_succ]
    | succ β =>
      simp only [List.replicate_succ, List.cons_append, List.zipWith_cons_cons, ih β]
      by_cases h : α ≤ β
      · simp [h]
      · simp [h]

theorem gtOf_eq (A B : List Bool → List Bool) (x : List Bool) :
    gtOf A B x = [decide ((B x).length < (A x).length)] := by
  unfold gtOf
  rw [onesOf_eq, onesOf_eq, lastBit_eq, zip_ones]
  generalize (A x).length = α
  generalize (B x).length = β
  by_cases h : α ≤ β
  · have : ¬ β < α := by omega
    simp [h, this, List.getLast?_replicate]
    split_ifs <;> simp
  · have : β < α := by omega
    simp [h, this]

end Cslib.Complexity.PermutationConsensus.Machine
