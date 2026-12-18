/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EnsembleComputationSizeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.EnsembleComputation.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ENSEMBLE COMPUTATION with sets of size at most 3 belongs to NP

This module proves `ensembleComputationSizeThree_mem_NP`: ENSEMBLE COMPUTATION restricted to
collections whose members have at most three elements belongs to NP.

An instance of the restricted problem is an ENSEMBLE COMPUTATION instance `(m, C, J)` each of
whose members has at most three elements. So a certificate for ENSEMBLE COMPUTATION, checked by the
polynomial-time verifier of `EnsembleComputation.ensembleComputation_mem_NP`, together with a check
that every member of `C` in the input lists at most three entries, gives the certificates for the
restricted problem.

The members of `C` are the self-delimiting blocks of the second field of the input, and the entries
of a member are the self-delimiting blocks of its payload. A finite-state scan run inside the block
of each member (`FrameMap.frameMap`) counts its entries up to four, and a second finite-state scan
checks that no member reached four, so the check takes polynomial time.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputationSizeThree

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open EnsembleComputation (EnsembleComputationInstance ensembleComputationDec)

/-! ### Counting the entries of a member -/

-- The number of blocks closed so far, once one more closes, capped at four.
private def bump (k : Fin 5) : Fin 5 := ⟨min (k.val + 1) 4, by omega⟩

-- One step of the count of the self-delimiting blocks of a bit string: the state records whether
-- a payload bit is due, and how many blocks have closed, capped at four.
private def countStep : Bool × Fin 5 → Bool → (Bool × Fin 5) × List Bool
  | (true, k), _ => ((false, k), [])
  | (false, k), true => ((true, k), [])
  | (false, k), false => ((false, bump k), [])

-- At the end of the bit string, nothing when at most three blocks closed, and one bit otherwise.
private def countFinish (q : Bool × Fin 5) : List Bool :=
  if q.2.val ≤ 3 then [] else [true]

private theorem scan_count_delimit (p r : List Bool) (k : Fin 5) :
    scan countStep countFinish (false, k) (delimit p ++ r) =
      scan countStep countFinish (false, bump k) r := by
  induction p with
  | nil => rfl
  | cons b p ih => simpa [delimit, scan, countStep] using ih

private theorem scan_count_frames (ps : List (List Bool)) (k : Fin 5) :
    scan countStep countFinish (false, k) (ps.map delimit).flatten =
      if k.val + ps.length ≤ 3 then [] else [true] := by
  induction ps generalizing k with
  | nil => simp [scan, countFinish]
  | cons p ps ih =>
    have h : (bump k).val + ps.length ≤ 3 ↔ k.val + (ps.length + 1) ≤ 3 := by
      change min (k.val + 1) 4 + ps.length ≤ 3 ↔ _
      omega
    rw [List.map_cons, List.flatten_cons, scan_count_delimit, ih, List.length_cons]
    exact if_congr h rfl rfl

/-! ### The check on the sizes of the members -/

-- One step of the test that a bit string has no bit `true`.
private def okStep (s b : Bool) : Bool × List Bool := (s && !b, [])

private def okFinish (s : Bool) : List Bool := [s]

private theorem scan_ok (l : List Bool) (s : Bool) :
    scan okStep okFinish s l = [s && l.all (!·)] := by
  induction l generalizing s with
  | nil => simp [scan, okFinish]
  | cons b l ih => simp [scan, okStep, ih, Bool.and_assoc]

-- The bits of the collection of an encoded instance `(m, C, J)`: the payload of the second frame.
private def membersField (x : List Bool) : List Bool := field true false (field false true x)

-- Whether every member of the collection of an encoded instance lists at most three entries.
private def sizeTest (x : List Bool) : Bool :=
  (scan okStep okFinish true (frameMap countStep countFinish (false, 0) (membersField x))).headD
    false

private theorem isPolyTime_sizeTest : IsPolyTime sizeTest := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  exact (polyField false true).comp ((polyField true false).comp
    ((polyFrameMap _ _ _).comp ((polyScan _ _ _).comp head)))

-- A bit string that decodes to a list of numbers is the concatenation of one self-delimiting block
-- per entry.
private theorem entries_of_decode {b : List Bool} {c : List ℕ}
    (h : bitDecode (α := List ℕ) b = some c) :
    ∃ qs : List (List Bool), b = (qs.map delimit).flatten ∧ qs.length = c.length := by
  rw [decode_list_nat] at h
  obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨qs, blocks_decode_sound hq, by simp⟩

private theorem all_members {bs : List (List Bool)} {C : List (List ℕ)}
    (h : bs.mapM (bitDecode (α := List ℕ)) = some C) :
    ((bs.map fun b => delimit (scan countStep countFinish (false, 0) b)).flatten).all (!·) =
      decide (∀ c ∈ C, c.length ≤ 3) := by
  induction bs generalizing C with
  | nil =>
    obtain rfl : C = [] := by simpa using h.symm
    simp
  | cons b bs ih =>
    rw [List.mapM_cons] at h
    cases hb : bitDecode (α := List ℕ) b with
    | none => simp [hb] at h
    | some c =>
      cases hbs : bs.mapM (bitDecode (α := List ℕ)) with
      | none => simp [hb, hbs] at h
      | some cs =>
        obtain rfl : C = c :: cs := by simpa [hb, hbs] using h.symm
        obtain ⟨qs, rfl, hlen⟩ := entries_of_decode hb
        rw [List.map_cons, List.flatten_cons, List.all_append, ih hbs, scan_count_frames]
        by_cases hq : qs.length ≤ 3
        · simp [hq, delimit, ← hlen]
        · simp [hq, delimit, ← hlen]

-- On an encoded instance, the check says whether every member of the collection has at most three
-- elements.
private theorem sizeTest_eq {x : List Bool} {i : EnsembleComputationInstance}
    (hd : bitDecode (α := EnsembleComputationInstance) x = some i) :
    sizeTest x = decide (∀ c ∈ i.2.1, c.length ≤ 3) := by
  obtain ⟨m, C, J⟩ := i
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hd
  obtain ⟨q, s, rfl, hq, -⟩ := decoded_pair_parts hr
  have hfield : membersField (delimit p ++ (delimit q ++ s)) = q := by
    simp [membersField, field_delimit]
  change (undelimitBlocks q).bind (List.mapM bitDecode) = some C at hq
  obtain ⟨bs, hbs, hC⟩ := Option.bind_eq_some_iff.mp hq
  rw [sizeTest, hfield, blocks_decode_sound hbs, frameMap_frames, scan_ok, all_members hC]
  simp

-- On every input, the restricted problem is ENSEMBLE COMPUTATION together with the check that
-- every member of the collection has at most three elements.
private theorem ensembleComputationSizeThreeDec_eq (x : List Bool) :
    ensembleComputationSizeThreeDec x = (ensembleComputationDec x && sizeTest x) := by
  classical
  delta ensembleComputationSizeThreeDec ensembleComputationDec
  cases hd : bitDecode (α := EnsembleComputationInstance) x with
  | none => rfl
  | some i =>
    rw [sizeTest_eq hd, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff, WellFormed]
    tauto

/-- **ENSEMBLE COMPUTATION with sets of size at most 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem ensembleComputationSizeThree_mem_NP :
    ensembleComputationSizeThreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := EnsembleComputation.ensembleComputation_mem_NP
  refine ⟨p, fun q => R q && sizeTest q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_sizeTest), fun x => ?_⟩
  rw [ensembleComputationSizeThreeDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputationSizeThree
