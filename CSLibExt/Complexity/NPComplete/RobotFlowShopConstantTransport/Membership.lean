/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportDefs
import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Hardness
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.CookLevin

/-!
# `F2;R1|t_j=T|C_max` belongs to NP

The instance `((p₁ⱼ, p₂ⱼ), T, K)` is decided through FLOW-SHOP SCHEDULING on `toFlowShop`, so
membership follows from `FlowShopScheduling.flowShopScheduling_mem_NP` along a polynomial-time
map on bit strings (`mem_NP_of_polyManyOneRed`).

The map copies the raw payloads of the input. It writes the number of processors `3`, the jobs
`[p₁ⱼ, T, p₂ⱼ]` and the bound `K`, raised to `1` when `K = 0` and every task has length `0`:
FLOW-SHOP SCHEDULING requires a positive deadline, and with the bound `0` a schedule exists exactly
when every task has length `0`. On a bit string that is not an instance, the jobs field ends with
an unterminated frame, which the FLOW-SHOP SCHEDULING decoder rejects.

The payload of `T` comes after the job list and is repeated in the middle of every job. A
finite-state scan turns the job list into tokens (the bits of `p₁ⱼ`, a slot, the bits of `p₂ⱼ`),
and the substitution machine of the equal-processing case writes the framed payload of `T` at
every slot. Two more scans check that every job is a pair and whether every task is `0`.

Hurink and Knust (2001), Section 2 (p. 201), note that `F2;R1|tⱼ|C_max` is the three-machine flow
shop in which the second machine is the robot; membership in NP is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open StreamScan MetaMathlibExt.ComplexityTheory
open FlowShopScheduling (bitDecode_nat_eq bitDecode_pair_eq decodeNat_eq_zero_iff)
open Cslib.Complexity.Karp.VetoManipulation (decode_frameList decode_prod_delimit)
open RobotFlowShopEqualProcessing (qOf qOf_eq polyQOf flatMap_seven flatMap_delimit polyBoolList
  nonEmpty polyNonEmpty nonEmpty_frames undelimitBlocks_append_true feasible_of_zero
  zero_of_feasible flow_decode)
open RobotFlowShopEqualProcessing.Interleave (subst core isPolyTime_core subst_lit core_eq)

/-! ### Tokens of the job list -/

-- States of the job scan: in the first payload, before a marker (`p1`), after it (`p1m`), before
-- a bit's own marker (`p1b`) or before the bit (`p1v`); in the second payload, before a marker
-- (`p2`) or before a bit (`p2v`).
inductive TokState | p1 | p1m | p1b | p1v | p2 | p2v
  deriving DecidableEq

instance : Fintype TokState := Fintype.ofList [.p1, .p1m, .p1b, .p1v, .p2, .p2v]
  (by intro q; cases q <;> simp)

-- A bit `b` of either payload becomes the literal tokens of `true, true, true, b`; the end of
-- the first payload becomes the literal tokens of `true, false` and a slot; the end of the job
-- becomes the literal tokens of `true, false` and of `false`.
def tokStep : TokState → Bool → TokState × List Bool
  | .p1, true => (.p1m, [])
  | .p1, false => (.p1, [])
  | .p1m, true => (.p1b, [])
  | .p1m, false => (.p2, [true, true, true, false, false])
  | .p1b, _ => (.p1v, [])
  | .p1v, b => (.p1, [true, true, true, true, true, true, true, b])
  | .p2, true => (.p2v, [])
  | .p2, false => (.p1, [true, true, true, false, true, false])
  | .p2v, b => (.p2, [true, true, true, true, true, true, true, b])

-- The tokens of a raw job list.
def jobToks : List Bool → List Bool := scan tokStep (fun _ => []) .p1

theorem delimit_job (P1 P2 : List Bool) :
    delimit (delimit P1 ++ P2) = (P1.flatMap fun b => [true, true, true, b]) ++ [true, false] ++
      (P2.flatMap fun b => [true, b]) ++ [false] := by
  rw [DenseSAT.Converter.delimit_eq, List.flatMap_append, DenseSAT.Converter.delimit_eq,
    List.flatMap_append, List.flatMap_assoc]
  simp

theorem scan_p1 (P1 r : List Bool) :
    scan tokStep (fun _ => []) .p1 ((P1.flatMap fun b => [true, true, true, b]) ++ r) =
      (P1.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        scan tokStep (fun _ => []) .p1 r := by
  induction P1 with
  | nil => rfl
  | cons b P1 ih => simp [scan, tokStep, ih]

theorem scan_p2 (P2 r : List Bool) :
    scan tokStep (fun _ => []) .p2 ((P2.flatMap fun b => [true, b]) ++ r) =
      (P2.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        scan tokStep (fun _ => []) .p2 r := by
  induction P2 with
  | nil => rfl
  | cons b P2 ih => simp [scan, tokStep, ih]

theorem jobToks_job (P1 P2 r : List Bool) :
    jobToks (delimit (delimit P1 ++ P2) ++ r) =
      (P1.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        [true, true, true, false, false] ++
        (P2.flatMap fun b => [true, true, true, true, true, true, true, b]) ++
        [true, true, true, false, true, false] ++ jobToks r := by
  rw [jobToks, delimit_job, List.append_assoc, List.append_assoc, List.append_assoc, scan_p1]
  simp only [List.cons_append, List.nil_append, scan, tokStep]
  rw [scan_p2]
  simp [scan, tokStep]

-- The jobs field of the flow-shop instance, from the tokens.
theorem subst_jobToks (T : List Bool) (Bs : List (List Bool × List Bool)) :
    subst ((delimit T).flatMap fun b => [true, b])
        (jobToks ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten) =
      (((Bs.map fun j => (j.1, T, j.2)).map fun j =>
        delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map delimit).flatten := by
  induction Bs with
  | nil => simp [jobToks, scan, subst]
  | cons j Bs ih =>
    have hslot (Q t : List Bool) : subst Q (false :: t) = Q ++ subst Q t := rfl
    have h1 : ([true, true, true, false, false] ++ ((j.2.flatMap fun b =>
        [true, true, true, true, true, true, true, b]) ++
        ([true, true, true, false, true, false] ++
        jobToks ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten))) =
        ([true, false].flatMap fun c => [true, c]) ++ (false ::
          (((j.2.flatMap fun b => [true, true, true, b]).flatMap fun c => [true, c]) ++
            (([true, false].flatMap fun c => [true, c]) ++ (([false].flatMap fun c => [true, c]) ++
              jobToks ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten)))) := by
      rw [flatMap_seven j.2]
      rfl
    simp only [List.map_cons, List.flatten_cons]
    rw [jobToks_job, flatMap_seven, List.append_assoc, List.append_assoc, List.append_assoc,
      h1, subst_lit, subst_lit, hslot, subst_lit, subst_lit, subst_lit, ih,
      DenseSAT.Converter.delimit_eq (delimit j.1 ++ delimit T ++ delimit j.2)]
    simp only [List.flatMap_append, flatMap_delimit]
    simp

/-! ### Validity and zero tests on the job list -/

-- Whether every job of a raw job list is a pair: its payload starts with a complete frame.
def okStep : Option TokState → Bool → Option TokState × List Bool
  | some .p1, false => (none, [])
  | some .p1b, false => (none, [])
  | some q, b => (some (tokStep q b).1, [])
  | none, _ => (none, [])

-- The pair test as a Boolean.
def pairsOk (x : List Bool) : Bool :=
  (scan okStep (fun q => [decide (q = some .p1)]) (some .p1) x).headD false

theorem okScan_none (r : List Bool) :
    scan okStep (fun q => [decide (q = some .p1)]) none r = [false] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, okStep] using ih

theorem okScan_p1 (P1 r : List Bool) :
    scan okStep (fun q => [decide (q = some .p1)]) (some .p1)
        ((P1.flatMap fun b => [true, true, true, b]) ++ r) =
      scan okStep (fun q => [decide (q = some .p1)]) (some .p1) r := by
  induction P1 with
  | nil => rfl
  | cons b P1 ih => simp [scan, okStep, tokStep, ih]

theorem okScan_p2 (P2 r : List Bool) :
    scan okStep (fun q => [decide (q = some .p1)]) (some .p2)
        ((P2.flatMap fun b => [true, b]) ++ r) =
      scan okStep (fun q => [decide (q = some .p1)]) (some .p2) r := by
  induction P2 with
  | nil => rfl
  | cons b P2 ih => simp [scan, okStep, tokStep, ih]

theorem okScan_job (P1 P2 r : List Bool) :
    scan okStep (fun q => [decide (q = some .p1)]) (some .p1) (delimit (delimit P1 ++ P2) ++ r) =
      scan okStep (fun q => [decide (q = some .p1)]) (some .p1) r := by
  rw [delimit_job, List.append_assoc, List.append_assoc, List.append_assoc, okScan_p1]
  simp only [List.cons_append, List.nil_append, scan, okStep, tokStep]
  rw [okScan_p2]
  simp [scan, okStep, tokStep]

theorem okScan_bad : ∀ (v r : List Bool), undelimit v = none →
    scan okStep (fun q => [decide (q = some .p1)]) (some .p1) (delimit v ++ r) = [false]
  | [], r, _ => by simp [delimit, scan, okStep, okScan_none]
  | [true], r, _ => by simp [delimit, scan, okStep, tokStep, okScan_none]
  | false :: _, _, h => by simp [undelimit] at h
  | true :: b :: v, r, h => by
    have hv : undelimit v = none := by
      simpa [undelimit] using h
    have := okScan_bad v r hv
    simpa [delimit, scan, okStep, tokStep] using this

theorem pairsOk_frames (vs : List (List Bool)) :
    pairsOk (vs.map delimit).flatten = true ↔ ∀ v ∈ vs, (undelimit v).isSome := by
  induction vs with
  | nil => simp [pairsOk, scan]
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons, List.mem_cons, forall_eq_or_imp]
    cases h : undelimit v with
    | none =>
      simp [pairsOk, okScan_bad v _ h]
    | some pr =>
      obtain ⟨P1, P2⟩ := pr
      rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h]
      have hs : pairsOk (delimit (delimit P1 ++ P2) ++ (vs.map delimit).flatten) =
          pairsOk (vs.map delimit).flatten := by
        simp only [pairsOk, okScan_job]
      rw [hs, ih]
      simp

-- Whether every job of a raw job list is `(0, 0)`: the frame `true, false, false`.
inductive ZState | z0 | z1 | z2
  deriving DecidableEq

instance : Fintype ZState := Fintype.ofList [.z0, .z1, .z2] (by intro q; cases q <;> simp)

-- The zero-job automaton; `none` is its dead state.
def zStep : Option ZState → Bool → Option ZState × List Bool
  | some .z0, true => (some .z1, [])
  | some .z1, false => (some .z2, [])
  | some .z2, false => (some .z0, [])
  | _, _ => (none, [])

-- The zero-job test as a Boolean.
def allZero (x : List Bool) : Bool :=
  (scan zStep (fun q => [decide (q = some .z0)]) (some .z0) x).headD false

theorem zScan_none (r : List Bool) :
    scan zStep (fun q => [decide (q = some .z0)]) none r = [false] := by
  induction r with
  | nil => rfl
  | cons b r ih => simpa [scan, zStep] using ih

theorem zScan_frame (v r : List Bool) :
    scan zStep (fun q => [decide (q = some .z0)]) (some .z0) (delimit v ++ r) =
      if v = [false] then scan zStep (fun q => [decide (q = some .z0)]) (some .z0) r
      else [false] := by
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · simp [delimit, scan, zStep, zScan_none]
  · cases b <;> simp [delimit, scan, zStep, zScan_none]
  · cases b <;> cases c <;> simp [delimit, scan, zStep, zScan_none]

theorem allZero_frames (vs : List (List Bool)) :
    allZero (vs.map delimit).flatten = true ↔ ∀ v ∈ vs, v = [false] := by
  induction vs with
  | nil => simp [allZero, scan]
  | cons v vs ih =>
    simp only [List.map_cons, List.flatten_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hv : v = [false]
    · have hs : allZero (delimit v ++ (vs.map delimit).flatten) =
          allZero (vs.map delimit).flatten := by
        simp only [allZero, zScan_frame, hv, ↓reduceIte]
      rw [hs, ih]
      simp [hv]
    · simp [allZero, zScan_frame, hv]

theorem pair_eq_zero (P1 P2 : List Bool) : delimit P1 ++ P2 = [false] ↔ P1 = [] ∧ P2 = [] := by
  rcases P1 with _ | ⟨b, P1⟩
  · simp [delimit]
  · simp [delimit]

/-! ### The map -/

-- The input of the substitution machine: the framed payload of `T` with each bit preceded by a
-- marker, then the tokens of the job list.
def pre (x : List Bool) : List Bool :=
  delimit (qOf (field true false (field false true x))) ++ jobToks (field true false x)

-- The raw jobs field of the flow-shop instance.
def jobsRaw (x : List Bool) : List Bool := core (pre x)

theorem polyJobs : IsPolyTime jobsRaw :=
  (polyAppend (((polyField false true).comp (polyField true false)).comp
      (polyQOf.comp polyDelimit))
    ((polyField true false).comp (polyScan _ _ _))).comp isPolyTime_core

-- The robot decoder succeeds.
def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field false true x)).isSome &&
    (undelimitBlocks (field true false x)).isSome && pairsOk (field true false x)

theorem polyValid : IsPolyTime valid := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  have hok : IsPolyTime pairsOk := (polyScan _ _ _).comp head
  exact IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·)
      (IsPolyTime.combine (· && ·) polyUndelimitIsSome
        ((polyField false true).comp polyUndelimitIsSome))
      ((polyField true false).comp polyUndelimitBlocksIsSome))
    ((polyField true false).comp hok)

-- The bound is `0` and every task has length `0`.
def zeroFix (x : List Bool) : Bool :=
  !nonEmpty (field false true (field false true x)) &&
    (!nonEmpty (field true false x) ||
      (!nonEmpty (field true false (field false true x)) && allZero (field true false x)))

theorem polyZeroFix : IsPolyTime zeroFix := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  have hz : IsPolyTime allZero := (polyScan _ _ _).comp head
  exact IsPolyTime.combine (fun a b => !a && b)
    (((polyField false true).comp (polyField false true)).comp polyNonEmpty)
    (IsPolyTime.combine (fun a b => !a || b) ((polyField true false).comp polyNonEmpty)
      (IsPolyTime.combine (fun a b => !a && b)
        (((polyField false true).comp (polyField true false)).comp polyNonEmpty)
        ((polyField true false).comp hz)))

-- The map: processors `3`, the jobs `[p₁ⱼ, T, p₂ⱼ]` (a rejecting suffix on a malformed input),
-- and the bound, raised to `1` when it is `0` and every task has length `0`.
def reduce (x : List Bool) : List Bool :=
  delimit (Computability.encodeNat 3) ++
    (delimit (jobsRaw x ++ (if valid x then [] else [true])) ++
      (field false true (field false true x) ++ (if zeroFix x then [true] else [])))

theorem polyReduce : IsPolyTime reduce := by
  have h₁ : IsPolyTime fun x => delimit (jobsRaw x ++ (if valid x then [] else [true])) :=
    (polyAppend polyJobs (polyValid.comp (polyBoolList fun b => if b then [] else [true]))).comp
      polyDelimit
  have h₂ : IsPolyTime fun x => if zeroFix x then [true] else [] :=
    polyZeroFix.comp (polyBoolList fun b => if b then [true] else [])
  exact polyAppend (KeyTheorems.PHCollapse.polyConst _)
    (polyAppend h₁ (polyAppend ((polyField false true).comp (polyField false true)) h₂))

/-! ### Correctness on well-framed inputs -/

-- The well-framed inputs: the framed list of jobs `delimit p₁ ++ p₂`, then `delimit T ++ K`.
def framed (Bs : List (List Bool × List Bool)) (T K : List Bool) : List Bool :=
  delimit ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten ++ (delimit T ++ K)

theorem fields_framed (Bs : List (List Bool × List Bool)) (T K : List Bool) :
    field true false (framed Bs T K) = ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten ∧
      field false true (framed Bs T K) = delimit T ++ K ∧
      field true false (field false true (framed Bs T K)) = T ∧
      field false true (field false true (framed Bs T K)) = K := by
  simp [framed, field_delimit]

theorem robot_decode (Bs : List (List Bool × List Bool)) (T K : List Bool) :
    bitDecode (α := RobotFlowShopConstantTransportInstance) (framed Bs T K) =
      some (Bs.map (fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2)),
        Computability.decodeNat T, Computability.decodeNat K) := by
  have hjob (j : List Bool × List Bool) : bitDecode (α := ℕ × ℕ) (delimit j.1 ++ j.2) =
      some (Computability.decodeNat j.1, Computability.decodeNat j.2) := by
    rw [decode_prod_delimit, bitDecode_nat_eq, bitDecode_nat_eq]
    rfl
  have hjobs : bitDecode (α := List (ℕ × ℕ)) ((Bs.map fun j => delimit j.1 ++ j.2).map
      delimit).flatten =
      some (Bs.map (fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2))) := by
    rw [decode_frameList, List.mapM_map,
      show (bitDecode (α := ℕ × ℕ) ∘ fun j : List Bool × List Bool => delimit j.1 ++ j.2) =
        fun j => pure (Computability.decodeNat j.1, Computability.decodeNat j.2) from funext hjob]
    exact List.mapM_pure
  rw [framed, decode_prod_delimit, hjobs, decode_prod_delimit, bitDecode_nat_eq, bitDecode_nat_eq]
  rfl

theorem jobsRaw_framed (Bs : List (List Bool × List Bool)) (T K : List Bool) :
    jobsRaw (framed Bs T K) =
      (((Bs.map fun j => (j.1, T, j.2)).map fun j =>
        delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map delimit).flatten := by
  obtain ⟨h1, -, h3, -⟩ := fields_framed Bs T K
  rw [jobsRaw, pre, h1, h3, qOf_eq, core_eq, subst_jobToks]

theorem valid_framed (Bs : List (List Bool × List Bool)) (T K : List Bool) :
    valid (framed Bs T K) = true := by
  obtain ⟨h1, h2, -, -⟩ := fields_framed Bs T K
  have hp : pairsOk ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten = true := by
    rw [pairsOk_frames]
    intro v hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
    simp
  rw [valid, h1, h2, undelimitBlocks_flatten_delimit, hp]
  simp [framed]

theorem zeroFix_framed (Bs : List (List Bool × List Bool)) (T K : List Bool) :
    zeroFix (framed Bs T K) = true ↔
      K = [] ∧ (Bs = [] ∨ (T = [] ∧ ∀ j ∈ Bs, j.1 = [] ∧ j.2 = [])) := by
  obtain ⟨h1, -, h3, h4⟩ := fields_framed Bs T K
  have hne : nonEmpty ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten = false ↔
      Bs = [] := by
    rw [nonEmpty_frames, List.map_eq_nil_iff]
  have hz : allZero ((Bs.map fun j => delimit j.1 ++ j.2).map delimit).flatten = true ↔
      ∀ j ∈ Bs, j.1 = [] ∧ j.2 = [] := by
    rw [allZero_frames]
    constructor
    · intro h j hj
      exact (pair_eq_zero j.1 j.2).1 (h _ (List.mem_map_of_mem hj))
    · intro h v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      exact (pair_eq_zero j.1 j.2).2 (h j hj)
  simp only [zeroFix, h1, h3, h4, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  rw [hne, hz]
  simp [nonEmpty, List.isEmpty_iff]

/-! ### Correctness on all bit strings -/

theorem pairs_of_ok : ∀ vs : List (List Bool), (∀ v ∈ vs, (undelimit v).isSome) →
    ∃ Bs : List (List Bool × List Bool), vs = Bs.map fun j => delimit j.1 ++ j.2
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨Bs, hBs⟩ := pairs_of_ok vs fun w hw => h w (List.mem_cons_of_mem _ hw)
    obtain ⟨⟨P1, P2⟩, hp⟩ := Option.isSome_iff_exists.1 (h v List.mem_cons_self)
    refine ⟨(P1, P2) :: Bs, ?_⟩
    rw [List.map_cons, ← hBs, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 hp]

theorem framed_of_valid (x : List Bool) (hv : valid x = true) :
    ∃ Bs T K, x = framed Bs T K := by
  simp only [valid, Bool.and_eq_true, Option.isSome_iff_exists] at hv
  obtain ⟨⟨⟨⟨⟨J, R⟩, h1⟩, ⟨⟨T, K⟩, h2⟩⟩, ⟨vs, h3⟩⟩, hok⟩ := hv
  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h1
  have hr : field false true x = R := by rw [hx]; simp [field_delimit]
  have hj : field true false x = J := by rw [hx]; simp [field_delimit]
  rw [hr] at h2
  rw [hj] at h3 hok
  have hR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h2
  have hJ : J = (vs.map delimit).flatten := blocks_decode_sound h3
  rw [hJ, pairsOk_frames] at hok
  obtain ⟨Bs, rfl⟩ := pairs_of_ok vs hok
  exact ⟨Bs, T, K, by rw [hx, hR, hJ]; rfl⟩

theorem robot_none_of_invalid (x : List Bool) (hv : valid x = false) :
    bitDecode (α := RobotFlowShopConstantTransportInstance) x = none := by
  cases h1 : undelimit x with
  | none => rw [bitDecode_pair_eq, h1]
  | some pr =>
    obtain ⟨J, R⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h1
    have hr : field false true x = R := by rw [hx]; simp [field_delimit]
    have hj : field true false x = J := by rw [hx]; simp [field_delimit]
    rw [hx, decode_prod_delimit]
    cases h2 : undelimit R with
    | none =>
      have : bitDecode (α := ℕ × ℕ) R = none := by rw [bitDecode_pair_eq, h2]
      simp [this]
    | some pr2 =>
      have hJ : bitDecode (α := List (ℕ × ℕ)) J = none := by
        cases h3 : undelimitBlocks J with
        | none =>
          change (undelimitBlocks J).bind _ = none
          rw [h3]
          rfl
        | some vs =>
          have hok : pairsOk J = false := by
            cases hp : pairsOk J with
            | false => rfl
            | true =>
              exfalso
              rw [valid, h1, hr, h2, hj, h3, hp] at hv
              simp at hv
          rw [blocks_decode_sound h3] at hok ⊢
          have hbad : ∃ v ∈ vs, undelimit v = none := by
            by_contra hc
            push Not at hc
            have : pairsOk (vs.map delimit).flatten = true :=
              (pairsOk_frames vs).2 fun v hv => Option.isSome_iff_ne_none.2 (hc v hv)
            rw [hok] at this
            exact Bool.false_ne_true this
          rw [decode_frameList]
          obtain ⟨v, hv, hn⟩ := hbad
          refine List.mapM_eq_none_iff.2 ⟨v, hv, ?_⟩
          rw [bitDecode_pair_eq, hn]
      rw [hJ]
      rfl

theorem wellFormed_iff {α : Type} (g h : α → ℕ) (xs : List α) (t D : ℕ) :
    FlowShopScheduling.WellFormed (3, xs.map (fun q => [g q, t, h q]), D) ↔ 0 < D := by
  simp [FlowShopScheduling.WellFormed]

theorem reduce_correct (x : List Bool) :
    robotFlowShopConstantTransportDec x =
      FlowShopScheduling.flowShopSchedulingDec (reduce x) := by
  classical
  cases hv : valid x with
  | false =>
    have hr := robot_none_of_invalid x hv
    have hj : bitDecode (α := List (List ℕ)) (jobsRaw x ++ [true]) = none := by
      change (undelimitBlocks _).bind _ = none
      rw [undelimitBlocks_append_true]
      rfl
    have hf : bitDecode (α := FlowShopScheduling.FlowShopSchedulingInstance) (reduce x) =
        none := by
      rw [reduce, decode_prod_delimit, decode_prod_delimit]
      simp only [hv, Bool.false_eq_true, ↓reduceIte, hj]
      simp
    simp [robotFlowShopConstantTransportDec, FlowShopScheduling.flowShopSchedulingDec, hr, hf]
  | true =>
    obtain ⟨Bs, T, K, rfl⟩ := framed_of_valid x hv
    have hmap : (Bs.map fun j => (j.1, T, j.2)).map (fun j => [Computability.decodeNat j.1,
        Computability.decodeNat j.2.1, Computability.decodeNat j.2.2]) =
        (Bs.map fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2)).map
          (fun q => [q.1, Computability.decodeNat T, q.2]) := by
      simp [List.map_map, Function.comp_def]
    have hR : robotFlowShopConstantTransportDec (framed Bs T K) =
        decide (FlowShopScheduling.FlowShopSchedulingFeasible
          (3, (Bs.map fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2)).map
            (fun q => [q.1, Computability.decodeNat T, q.2]), Computability.decodeNat K)) := by
      simp [robotFlowShopConstantTransportDec, robot_decode, WellFormed,
        RobotFlowShopConstantTransportFeasible, toFlowShop]
    have hF (D : List Bool) (hD : reduce (framed Bs T K) = delimit (Computability.encodeNat 3) ++
        (delimit (((Bs.map fun j => (j.1, T, j.2)).map fun j =>
          delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map delimit).flatten ++ D)) :
        FlowShopScheduling.flowShopSchedulingDec (reduce (framed Bs T K)) =
          decide (FlowShopScheduling.WellFormed
              (3, (Bs.map fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2)).map
                (fun q => [q.1, Computability.decodeNat T, q.2]), Computability.decodeNat D) ∧
            FlowShopScheduling.FlowShopSchedulingFeasible
              (3, (Bs.map fun j => (Computability.decodeNat j.1, Computability.decodeNat j.2)).map
                (fun q => [q.1, Computability.decodeNat T, q.2]), Computability.decodeNat D)) := by
      rw [FlowShopScheduling.flowShopSchedulingDec, hD, flow_decode, hmap]
    rw [hR]
    obtain ⟨-, -, -, hk⟩ := fields_framed Bs T K
    cases hz : zeroFix (framed Bs T K) with
    | true =>
      obtain ⟨rfl, hzero⟩ := (zeroFix_framed Bs T K).1 hz
      have hall : ∀ job ∈ (Bs.map fun j => (Computability.decodeNat j.1,
          Computability.decodeNat j.2)).map (fun q => [q.1, Computability.decodeNat T, q.2]),
          ∀ l ∈ job, l = 0 := by
        intro job hjob l hl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hjob
        obtain ⟨j, hj, rfl⟩ := hjob
        rcases hzero with rfl | ⟨rfl, hzero⟩
        · simp at hj
        · obtain ⟨h1, h2⟩ := hzero j hj
          rw [h1, h2] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
          exact hl
      rw [hF [true] (by simp [reduce, jobsRaw_framed, hv, hk, hz, Function.comp_def])]
      simp only [decide_eq_decide]
      constructor
      · intro _
        exact ⟨(wellFormed_iff _ _ _ _ _).2 (by decide), feasible_of_zero hall⟩
      · intro _
        exact feasible_of_zero hall
    | false =>
      rw [hF K (by simp [reduce, jobsRaw_framed, hv, hk, hz, Function.comp_def])]
      simp only [decide_eq_decide, wellFormed_iff]
      rcases Nat.eq_zero_or_pos (Computability.decodeNat K) with h0 | hpos
      · rw [h0]
        simp only [lt_self_iff_false, false_and, iff_false]
        intro hfeas
        have hz' := zero_of_feasible
          (fun q : ℕ × ℕ => (q.1, Computability.decodeNat T, q.2)) hfeas
        have hK : K = [] := (decodeNat_eq_zero_iff K).1 h0
        have : zeroFix (framed Bs T K) = true := by
          rw [zeroFix_framed]
          refine ⟨hK, ?_⟩
          rcases Bs with _ | ⟨j₀, Bs⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨?_, fun j hj => ?_⟩
            · obtain ⟨-, ht, -⟩ := hz' _ (List.mem_map_of_mem (List.mem_cons_self (a := j₀)))
              exact (decodeNat_eq_zero_iff T).1 ht
            · obtain ⟨h1, -, h2⟩ := hz' _ (List.mem_map_of_mem hj)
              exact ⟨(decodeNat_eq_zero_iff _).1 h1, (decodeNat_eq_zero_iff _).1 h2⟩
        rw [hz] at this
        exact Bool.false_ne_true this
      · simp [hpos]

/-- **F2;R1|t_j=T|C_max belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem robotFlowShopConstantTransport_mem_NP :
    robotFlowShopConstantTransportDec ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed
    FlowShopScheduling.flowShopScheduling_mem_NP ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
