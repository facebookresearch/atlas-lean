/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.MinOnesThreeSat
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# 3-SAT WITH BOUNDED OCCURRENCES belongs to NP

This module proves `boundedOccurrenceThreeSat_mem_NP`. An instance `(n, φ)` of 3-SAT WITH BOUNDED
OCCURRENCES is a yes-instance exactly when `(n, φ, n)` is a yes-instance of MINIMUM ONES 3-SAT and
no variable has five or more literal occurrences in `φ`: with the bound `n`, the condition of
MINIMUM ONES 3-SAT on the number of true variables holds for every assignment of the `n`
variables. MINIMUM ONES 3-SAT belongs to NP (`MinOnesThreeSat.minOnesThreeSat_npComplete`), so its
preimage under a polynomial-time map does too, and a polynomial-time check can be added to the
verifier.

The map copies the payload of the first frame of the input, the number of variables, to its end
and frames the rest. The check lists the variables of the literal occurrences of the formula, one
frame each holding the canonical binary code of the variable, and tests that no frame occurs five
times or more (`FrameCount.countCheck`); it also rejects an input without a complete first frame.
The codes are made canonical first, because the input may write a variable in more than one way:
the decoder reads a missing leading bit as `1`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Logic.LegacyPL

/-! ### Decoded lists in their raw frames -/

-- A decoded list is the concatenation of the frames of raw payloads, one per element, each
-- decoding to its element.
private theorem list_parts {α : Type} [BitstringEncoding α] :
    ∀ (r : List Bool) (as : List α), bitDecode r = some as →
      ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
        List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  intro r
  induction h : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    intro as hd
    cases r with
    | nil =>
      have h0 : bitDecode (α := List α) [] = some [] := rfl
      rw [h0] at hd
      cases hd
      exact ⟨[], rfl, List.Forall₂.nil⟩
    | cons b r' =>
      cases hu : undelimit (b :: r') with
      | none =>
        rw [decode_list_none_of_undelimit_none (by simp) hu] at hd
        cases hd
      | some pr =>
        obtain ⟨p, rest⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [he, decode_list_delimit] at hd
        obtain ⟨a, ha, hd'⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨as', hrest, rfl⟩ := Option.map_eq_some_iff.mp hd'
        have hl : rest.length < n := by
          rw [← h, he, List.length_append, length_delimit]
          omega
        obtain ⟨ps, hps, hf⟩ := ih _ hl rest rfl as' hrest
        exact ⟨p :: ps, by rw [he, hps]; rfl, List.Forall₂.cons ha hf⟩

-- Removing one level of frames from a sequence of frames concatenates their payloads.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-! ### The canonical code of the variable of a literal -/

-- The scan of the raw code `δ(q) ++ [b]` of a literal: it copies the payload `q` of the first
-- frame, ignores what follows, and appends `true` when `q` ends with `false`. The state records
-- whether the frame is over, whether a payload bit is due, and the last payload bit read.
private def varStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, true, _), e => ((false, false, some e), [e])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, l), [])

private def varFinish : Bool × Bool × Option Bool → List Bool
  | (_, _, l) => if l = some false then [true] else []

-- Once the frame is over, the scan reads the rest of the input without output.
private theorem scan_varStep_done (s : Bool × Option Bool) :
    ∀ rest, scan varStep varFinish (true, s) rest = varFinish (true, s)
  | [] => rfl
  | _ :: rest => by simpa [scan, varStep] using scan_varStep_done s rest

-- On a complete frame, the scan copies its payload and remembers its last bit.
private theorem scan_varStep_frame (q rest : List Bool) (l : Option Bool) :
    scan varStep varFinish (false, false, l) (delimit q ++ rest) =
      q ++ scan varStep varFinish (true, false, q.getLast?.or l) rest := by
  induction q generalizing l with
  | nil => simp [delimit, scan, varStep]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, varStep, List.nil_append, ih]
    cases q with
    | nil => simp
    | cons c cs =>
      cases hz : (c :: cs).getLast? with
      | none => simp at hz
      | some z => simp [List.getLast?_cons_cons, hz]

-- The scan sends the raw code of a literal to the canonical binary code of its variable.
private theorem scan_varStep_literal {p : List Bool} {a : ℕ × Bool}
    (h : bitDecode p = some a) :
    scan varStep varFinish (false, false, none) p = encodeNat a.1 := by
  obtain ⟨v, b⟩ := a
  obtain ⟨q, rest, rfl, hq, -⟩ := decoded_pair_parts h
  have hv : decodeNat q = v := Option.some.inj hq
  rw [scan_varStep_frame, scan_varStep_done, ← hv, ← FramedCNF.normalizeNat_eq_encode_decode]
  cases hl : q.getLast? with
  | none => simp [varFinish, FramedCNF.normalizeNat, hl]
  | some c => cases c <;> simp [varFinish, FramedCNF.normalizeNat, hl]

/-! ### The occurrence check -/

-- The frames of the canonical codes of the variables of the literal occurrences, in order.
private def varCodes (x : List Bool) : List Bool :=
  frameMap varStep varFinish (false, false, none) (unframeBits (field false true x))

-- The raw clause payloads of a decoded formula, with their frames removed, are the frames of the
-- raw codes of its literal occurrences.
private theorem unframe_cnf {r : List Bool} {φ : CNF} (h : bitDecode r = some φ) :
    ∃ L : List (List Bool), unframeBits r = (L.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := ℕ × Bool) p = some a) L φ.flatten := by
  obtain ⟨cs, rfl, hcs⟩ := list_parts r φ h
  rw [unframeBits_frames]
  clear h
  induction hcs with
  | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
  | @cons c clause cs φ' hc _ ih =>
    obtain ⟨ls, rfl, hls⟩ := list_parts c clause hc
    obtain ⟨L, hL, hf⟩ := ih
    refine ⟨ls ++ L, ?_, ?_⟩
    · simp [hL]
    · rw [List.flatten_cons]
      exact List.rel_append hls hf

-- On an input `δ(p) ++ r` whose formula part `r` decodes to `φ`, the frames of the canonical codes
-- of the variables of the literal occurrences of `φ`.
private theorem varCodes_eq {p r : List Bool} {φ : CNF} (h : bitDecode r = some φ) :
    varCodes (delimit p ++ r) = (φ.flatten.map fun a => delimit (encodeNat a.1)).flatten := by
  obtain ⟨L, hL, hf⟩ := unframe_cnf h
  rw [varCodes, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [hL, frameMap_frames]
  congr 1
  clear hL
  generalize φ.flatten = lits at hf
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp [scan_varStep_literal ha, ih]

-- The counter of the multiplicity check: a frame may occur fewer than five times.
private def five : List Bool := [true, true, true, true, true]

-- On the frames of the canonical codes of the variables of a list of literals, the multiplicity
-- check says that the variable of each literal has at most four occurrences.
private theorem countCheck_codes (lits : List (ℕ × Bool)) :
    FrameCount.countCheck false (lits.map fun a => delimit (encodeNat a.1)).flatten five =
      decide (∀ a ∈ lits, (lits.filter fun l => l.1 == a.1).length ≤ 4) := by
  have hm : (lits.map fun a => delimit (encodeNat a.1)) =
      ((lits.map Prod.fst).map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat :=
    Function.LeftInverse.injective decode_encodeNat
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  have hc (v : ℕ) : (lits.map Prod.fst).count v = (lits.filter fun l => l.1 == v).length := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj, hc]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  refine forall₂_congr fun a _ => ?_
  simp [five]
  omega

-- Whether the input has a complete first frame and every variable has fewer than five literal
-- occurrences.
private def occCheck (x : List Bool) : Bool :=
  (undelimit x).isSome && FrameCount.countCheck false (varCodes x) five

private theorem isPolyTime_occCheck : IsPolyTime occCheck := by
  have hv : IsPolyTime varCodes :=
    (polyField false true).comp ((polyBlocks _ _ _).comp (polyFrameMap _ _ _))
  have hc : IsPolyTime fun x => FrameCount.countCheck false (varCodes x) five :=
    (polyPair hv (isPolyTime_const five)).comp (FrameCount.isPolyTime_countCheck false)
  exact IsPolyTime.combine (· && ·) polyUndelimitIsSome hc

/-! ### The MINIMUM ONES 3-SAT instance -/

-- From the encoding of `(n, φ)`, the encoding of the MINIMUM ONES 3-SAT instance `(n, φ, n)`:
-- the first frame, the rest framed, and the payload of the first frame again.
private def toMinOnes (x : List Bool) : List Bool :=
  delimit (field true false x) ++ delimit (field false true x) ++ field true false x

private theorem isPolyTime_toMinOnes : IsPolyTime toMinOnes :=
  polyAppend (polyAppend ((polyField true false).comp polyDelimit)
    ((polyField false true).comp polyDelimit)) (polyField true false)

-- With bound `n`, the condition of MINIMUM ONES 3-SAT on the number of true variables holds for
-- every assignment of `n` variables.
private theorem minOnesFeasible_iff (n : ℕ) (φ : CNF) :
    MinOnesThreeSat.MinOnesThreeSatFeasible (n, φ, n) ↔
      BoundedOccurrenceThreeSatFeasible (n, φ) := by
  constructor
  · rintro ⟨assign, hl, hs, -⟩
    exact ⟨assign, hl, hs⟩
  · rintro ⟨assign, hl, hs⟩
    exact ⟨assign, hl, hs, (List.length_filter_le _ _).trans hl.le⟩

-- When every variable of `φ` is less than `n`, bounding the occurrences of every `v < n` is
-- bounding those of the variable of every literal occurrence.
private theorem occurrences_iff {n : ℕ} {φ : CNF}
    (hc : ∀ clause ∈ φ, clause.length = 3 ∧ ∀ l ∈ clause, l.1 < n) :
    (∀ v < n, (φ.flatten.filter fun l => l.1 == v).length ≤ 4) ↔
      ∀ a ∈ φ.flatten, (φ.flatten.filter fun l => l.1 == a.1).length ≤ 4 := by
  constructor
  · intro h a ha
    obtain ⟨clause, hcl, hac⟩ := List.mem_flatten.mp ha
    exact h a.1 ((hc clause hcl).2 a hac)
  · intro h v _
    by_cases hv : ∃ a ∈ φ.flatten, a.1 = v
    · obtain ⟨a, ha, rfl⟩ := hv
      exact h a ha
    · have he : φ.flatten.filter (fun l => l.1 == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using fun h' => hv ⟨a, ha, h'⟩
      simp [he]

-- On every input, the problem is MINIMUM ONES 3-SAT on the mapped input together with the
-- occurrence check.
private theorem dec_eq (x : List Bool) :
    boundedOccurrenceThreeSatDec x =
      (MinOnesThreeSat.minOnesThreeSatDec (toMinOnes x) && occCheck x) := by
  classical
  delta boundedOccurrenceThreeSatDec MinOnesThreeSat.minOnesThreeSatDec
  cases hu : undelimit x with
  | none =>
    have hd : bitDecode (α := BoundedOccurrenceThreeSatInstance) x = none := by
      conv_lhs => unfold bitDecode; simp only [BitstringEncoding.toEncoding]
      rw [hu]
    simp [hd, occCheck, hu]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    have hp : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
    have hdx : bitDecode (α := BoundedOccurrenceThreeSatInstance) (delimit p ++ r) =
        (bitDecode (α := CNF) r).map fun φ => (decodeNat p, φ) := by
      conv_lhs => unfold bitDecode; simp only [BitstringEncoding.toEncoding]
      rw [undelimit_delimit]
      dsimp only
      rw [hp]
      cases bitDecode (α := CNF) r <;> rfl
    have hdm : bitDecode (α := MinOnesThreeSat.MinOnesThreeSatInstance)
        (toMinOnes (delimit p ++ r)) =
          (bitDecode (α := CNF) r).map fun φ => (decodeNat p, φ, decodeNat p) := by
      have ht : toMinOnes (delimit p ++ r) = delimit p ++ (delimit r ++ p) := by
        simp [toMinOnes, field_delimit]
      have hr2 : bitDecode (α := CNF × ℕ) (delimit r ++ p) =
          (bitDecode (α := CNF) r).map fun φ => (φ, decodeNat p) := by
        conv_lhs => unfold bitDecode; simp only [BitstringEncoding.toEncoding]
        rw [undelimit_delimit]
        dsimp only
        rw [hp]
        cases bitDecode (α := CNF) r <;> rfl
      rw [ht]
      conv_lhs => unfold bitDecode; simp only [BitstringEncoding.toEncoding]
      rw [undelimit_delimit]
      dsimp only
      rw [hp, hr2]
      cases bitDecode (α := CNF) r <;> rfl
    rw [hdx, hdm]
    cases hr : bitDecode (α := CNF) r with
    | none => simp
    | some φ =>
      simp only [Option.map_some, occCheck, undelimit_delimit, Option.isSome_some,
        Bool.true_and, varCodes_eq hr, countCheck_codes]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, WellFormed, MinOnesThreeSat.WellFormed, minOnesFeasible_iff]
      constructor
      · rintro ⟨⟨hc, ho⟩, hf⟩
        exact ⟨⟨hc, hf⟩, (occurrences_iff hc).mp ho⟩
      · rintro ⟨⟨hc, hf⟩, ho⟩
        exact ⟨⟨hc, (occurrences_iff hc).mpr ho⟩, hf⟩

/-- **3-SAT WITH BOUNDED OCCURRENCES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem boundedOccurrenceThreeSat_mem_NP :
    boundedOccurrenceThreeSatDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := comp_mem_NP MinOnesThreeSat.minOnesThreeSat_npComplete.1
    isPolyTime_toMinOnes
  refine ⟨p, fun q => R q && occCheck q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_occCheck), fun x => ?_⟩
  rw [dec_eq, Bool.and_eq_true]
  change (MinOnesThreeSat.minOnesThreeSatDec ∘ toMinOnes) x = true ∧ _ ↔ _
  rw [hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
