/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Parse
import Mathlib.Data.List.Zip

/-!
# Streams over the mask and phasing of a certificate

The certificate carries the removed SNPs and the phasing as one bit string that alternates the
two. The passes below read that string.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The bit string that alternates the bits of two lists. -/
def interleave (L h : List Bool) : List Bool := (List.zip L h).flatMap fun p => [p.1, p.2]

/-- The pairs read off an alternating bit string; a final unpaired bit is dropped. -/
def pairUpList : List Bool → List E
  | a :: b :: rest => (a, b) :: pairUpList rest
  | _ => []

theorem pairUpList_interleave (L h : List Bool) : pairUpList (interleave L h) = List.zip L h := by
  induction L generalizing h with
  | nil => simp [interleave, pairUpList]
  | cons a L ih =>
    cases h with
    | nil => simp [interleave, pairUpList]
    | cons b h => simpa [interleave, pairUpList] using ih h

theorem exists_interleave : ∀ l : List Bool, l.length % 2 = 0 →
    ∃ L h : List Bool, L.length = h.length ∧ l = interleave L h
  | [], _ => ⟨[], [], rfl, rfl⟩
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    obtain ⟨L, h', hl, he⟩ := exists_interleave rest (by simp at h; omega)
    exact ⟨a :: L, b :: h', by simp [hl], by simp [interleave, he]⟩
termination_by l => l.length

/-- The frame of a pair read from the alternating string. -/
def entryFrame (a b : Bool) : List Bool := delimit (bitEncode ((a, b) : E))

/-- Read an alternating string as the encoding of its list of pairs. -/
def pairUp : List Bool → List Bool :=
  scan (fun (q : Option Bool) b => match q with
    | none => (some b, [])
    | some a => (none, entryFrame a b)) (fun _ => []) none

theorem pairUp_spec : ∀ l : List Bool, pairUp l = bitEncode (pairUpList l)
  | [] => rfl
  | [a] => by simp [pairUp, scan, pairUpList, bitEncode_nil]
  | a :: b :: rest => by
    have ih := pairUp_spec rest
    simp only [pairUp, scan] at ih ⊢
    rw [pairUpList, bitEncode_cons, ih]
    simp [entryFrame]
termination_by l => l.length

theorem rep_lhOf : Rep (fun r : RawBits => pairUpList r.bits) :=
  ⟨pairUp, polyScan _ _ _, fun r => by simpa [bitEncode_raw] using pairUp_spec r.bits⟩

/-- The bits at even positions of a bit string: the removed SNPs of a certificate. -/
def evenBits : List Bool → List Bool :=
  scan (fun (q : Bool) b => (!q, if q then [] else [b])) (fun _ => []) false

theorem evenBits_cons2 (a b : Bool) (rest : List Bool) :
    evenBits (a :: b :: rest) = a :: evenBits rest := by
  simp [evenBits, scan]

theorem evenBits_interleave (L h : List Bool) (hl : L.length = h.length) :
    evenBits (interleave L h) = L := by
  induction L generalizing h with
  | nil => cases h <;> simp_all [interleave, evenBits, scan]
  | cons a L ih =>
    cases h with
    | nil => simp at hl
    | cons b h =>
      have := ih h (by simpa using hl)
      simp only [interleave, List.zip_cons_cons, List.flatMap_cons, List.cons_append,
        List.nil_append, evenBits_cons2] at this ⊢
      rw [this]

/-- Whether a bit string has even length. -/
def evenFlag : List Bool → List Bool :=
  scan (fun (q : Bool) _ => (!q, [])) (fun q => [!q]) false

theorem evenFlag_spec (l : List Bool) : evenFlag l = [decide (l.length % 2 = 0)] := by
  suffices h : ∀ (q : Bool) (l : List Bool),
      scan (fun (q : Bool) (_ : Bool) => (!q, ([] : List Bool))) (fun q => [!q]) q l =
        [!(if l.length % 2 = 0 then q else !q)] from by
    rw [evenFlag, h]
    by_cases hl : l.length % 2 = 0 <;> simp [hl]
  intro q l
  induction l generalizing q with
  | nil => simp [scan]
  | cons c l ih =>
    simp only [scan, List.nil_append, ih, List.length_cons]
    by_cases hl : l.length % 2 = 0
    · have : (l.length + 1) % 2 ≠ 0 := by omega
      simp [hl, this]
    · have : (l.length + 1) % 2 = 0 := by omega
      simp [hl, this]

/-- One mark for each pair of an alternating string. -/
def pairMarks : List Bool → List Bool :=
  scan (fun (q : Bool) _ => (!q, if q then [true, true, false] else [])) (fun _ => []) false

theorem pairMarks_cons2 (a b : Bool) (rest : List Bool) :
    pairMarks (a :: b :: rest) = [true, true, false] ++ pairMarks rest := by
  simp [pairMarks, scan]

theorem pairMarks_interleave (L h : List Bool) :
    pairMarks (interleave L h) =
      (List.replicate (List.zip L h).length [true, true, false]).flatten := by
  induction L generalizing h with
  | nil => cases h <;> simp [interleave, pairMarks, scan]
  | cons a L ih =>
    cases h with
    | nil => simp [interleave, pairMarks, scan]
    | cons b h =>
      have := ih h
      simp only [interleave, List.zip_cons_cons, List.flatMap_cons, List.cons_append,
        List.nil_append, pairMarks_cons2, List.length_cons, List.replicate_succ,
        List.flatten_cons] at this ⊢
      rw [this]

/-- One true bit for each bit of the input. -/
def allTrue : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()

theorem allTrue_spec (l : List Bool) : allTrue l = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h : allTrue (b :: l) = true :: allTrue l := by simp [allTrue, scan]
    rw [h, ih]
    simp [List.replicate_succ]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
