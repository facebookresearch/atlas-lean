/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinPackingFixedBinsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# BIN PACKING with a fixed number `K ≥ 2` of bins belongs to NP

For every fixed number `K` of bins, the decision problem `binPackingFixedBinsDec K` belongs to
NP. Its instances are a list of item sizes and a bin capacity `B`; it accepts exactly the
well-formed instances (every size and `B` positive) whose items fit into `K` bins of capacity
`B`.

The proof reduces it to BIN PACKING (`BinPacking.binPackingDec`), whose membership in NP is
`BinPacking.binPacking_mem_NP`, by a polynomial-time map on bit strings. On the encoding of a
well-formed instance, the map appends the encoding of `K` to the instance's two fields. It sends
every other bit string, malformed instances and undecodable strings alike, to the empty string,
which BIN PACKING rejects. The map is a composition of finite-state scans.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.BinPackingFixedBins.binPackingFixedBins_mem_NP`:
  BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BinPackingFixedBins

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool

/-! ### The reduction to BIN PACKING -/

-- A one-branch case split, with the empty string as the other branch: copy the rest of the input
-- after a leading `true`, and output nothing after a leading `false`.
private def gateStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some true, b => (some true, [b])
  | some false, _ => (some false, [])

private def gate : Bits → Bits := scan gateStep (fun _ => []) none

private theorem gate_cons (b : Bool) (y : Bits) : gate (b :: y) = if b then y else [] := by
  have copy : ∀ y : Bits, scan gateStep (fun _ => []) (some true) y = y := by
    intro y
    induction y with
    | nil => rfl
    | cons c y ih => simp [scan, gateStep, ih]
  have drop : ∀ y : Bits, scan gateStep (fun _ => []) (some false) y = [] := by
    intro y
    induction y with
    | nil => rfl
    | cons c y ih => simp [scan, gateStep, ih]
  cases b <;> simp [gate, scan, gateStep, copy, drop]

-- The input is a frame followed by a suffix, and every frame inside the first frame's payload,
-- as well as the suffix, is nonempty. The suffix is tested as one more frame.
private def accept (x : Bits) : Bool :=
  (undelimit x).isSome &&
    EqualCardinalityPartition.positive (field true false x ++ delimit (field false true x))

-- The two fields of the input, each framed, followed by the encoding of `K`.
private def withBinsRaw (K : ℕ) (x : Bits) : Bits :=
  delimit (field true false x) ++ (delimit (field false true x) ++ encodeNat K)

private def reduce (K : ℕ) (x : Bits) : Bits := gate ([accept x] ++ withBinsRaw K x)

private theorem poly_reduce (K : ℕ) : IsPolyTime (reduce K) := by
  have hpos : IsPolyTime EqualCardinalityPartition.positive :=
    (polyBlocks _ _ _).comp (isPolyTime_dup.comp (isPolyTime_heads fun b _ => !b))
  have hacc : IsPolyTime accept :=
    IsPolyTime.combine Bool.and polyUndelimitIsSome
      ((polyAppend (polyField true false) ((polyField false true).comp polyDelimit)).comp hpos)
  have hraw : IsPolyTime (withBinsRaw K) :=
    polyAppend ((polyField true false).comp polyDelimit)
      (polyAppend ((polyField false true).comp polyDelimit)
        (KeyTheorems.PHCollapse.polyConst (encodeNat K)))
  exact (polyAppend (hacc.comp isPolyTime_singleton) hraw).comp (polyScan _ _ _)

private theorem reduce_eq (K : ℕ) (x : Bits) :
    reduce K x = if accept x then withBinsRaw K x else [] :=
  gate_cons _ _

private theorem binPackingDec_nil : BinPacking.binPackingDec [] = false := rfl

-- Decoding a pair reads the first frame, then the rest.
private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : Bits) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_nat (p : Bits) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

private theorem reduce_correct (K : ℕ) (x : Bits) :
    binPackingFixedBinsDec K x = BinPacking.binPackingDec (reduce K x) := by
  classical
  rw [reduce_eq]
  unfold binPackingFixedBinsDec
  cases hx : undelimit x with
  | none =>
    have hacc : accept x = false := by simp [accept, hx]
    have hd : bitDecode (α := BinPackingFixedBinsInstance) x = none := by
      rw [decode_pair, hx]
    rw [hacc, ite_eq_right Bool.false_ne_true, binPackingDec_nil, hd]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have hxe : x = delimit p ++ r := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hx
    have hf1 : field true false x = p := by simp [hxe, field_delimit]
    have hf2 : field false true x = r := by simp [hxe, field_delimit]
    have hraw : withBinsRaw K x = delimit p ++ (delimit r ++ encodeNat K) := by
      rw [withBinsRaw, hf1, hf2]
    have hacc : accept x = EqualCardinalityPartition.positive (p ++ delimit r) := by
      simp [accept, hx, hf1, hf2]
    -- Decoding the instance and its BIN PACKING image goes through the same two fields.
    have hdx : bitDecode (α := BinPackingFixedBinsInstance) x =
        (bitDecode (α := List ℕ) p).map fun L => (L, decodeNat r) := by
      rw [decode_pair, hx]
      dsimp only
      rw [decode_nat]
      cases bitDecode (α := List ℕ) p <;> rfl
    have hdy : bitDecode (α := BinPacking.BinPackingInstance)
        (delimit p ++ (delimit r ++ encodeNat K)) =
        (bitDecode (α := List ℕ) p).map fun L => (L, decodeNat r, K) := by
      rw [decode_pair, undelimit_delimit]
      dsimp only
      rw [decode_pair, undelimit_delimit]
      dsimp only
      rw [decode_nat, decode_nat, decode_encodeNat]
      cases bitDecode (α := List ℕ) p <;> rfl
    have himage : BinPacking.binPackingDec (delimit p ++ (delimit r ++ encodeNat K)) =
        match (bitDecode (α := List ℕ) p).map fun L => (L, decodeNat r, K) with
        | some i => decide (BinPacking.BinPackingFeasible i)
        | none => false := by
      unfold BinPacking.binPackingDec
      rw [hdy]
      rfl
    rw [hacc, hraw, hdx]
    cases hp : bitDecode (α := List ℕ) p with
    | none =>
      by_cases ha : EqualCardinalityPartition.positive (p ++ delimit r) = true
      · rw [ite_eq_left ha, himage, hp]
        rfl
      · rw [ite_eq_right ha, binPackingDec_nil]
        rfl
    | some L =>
      -- `p` is a sequence of frames whose payloads decode to the item sizes.
      obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp ((decode_list_nat p).symm.trans hp)
      have hpe : p = EqualCardinalityPartition.frames ps := blocks_decode_sound hps
      have hwf : WellFormed (ps.map decodeNat, decodeNat r) ↔
          EqualCardinalityPartition.positive (p ++ delimit r) = true := by
        have hcat : p ++ delimit r = EqualCardinalityPartition.frames (ps ++ [r]) := by
          simp [hpe, EqualCardinalityPartition.frames]
        rw [hcat, EqualCardinalityPartition.positive_frames, WellFormed]
        simp only [List.mem_append, List.mem_singleton, List.mem_map, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, EqualCardinalityPartition.decodeNat_pos_iff,
          or_imp, forall_and, forall_eq]
      simp only [Option.map_some]
      by_cases ha : EqualCardinalityPartition.positive (p ++ delimit r) = true
      · rw [ite_eq_left ha, himage, hp]
        simp only [Option.map_some, withBins, hwf.mpr ha, true_and]
      · rw [ite_eq_right ha, binPackingDec_nil]
        simp only [decide_eq_false_iff_not, not_and]
        exact fun h => absurd (hwf.mp h) ha

-- The hypothesis `hK` belongs to the wanted statement and is kept, but the proof does not use
-- it: membership holds for every number of bins. For this reason the unused-variables linter
-- is off and `unusedArguments` is silenced here.
set_option linter.unusedVariables false in
/-- **BIN PACKING belongs to NP for every fixed number `K ≥ 2` of bins.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
@[nolint unusedArguments]
public theorem binPackingFixedBins_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    binPackingFixedBinsDec K ∈ Cslib.Complexity.NP := by
  have h : binPackingFixedBinsDec K = BinPacking.binPackingDec ∘ reduce K :=
    funext (reduce_correct K)
  rw [h]
  exact comp_mem_NP BinPacking.binPacking_mem_NP (poly_reduce K)

end MetaMathlibExt.Complexity.NPComplete.BinPackingFixedBins
