/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.CertificateInput
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Frames
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Instance
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Move
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.PathsMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# What the verifier accepts

Relate the raw byte-level moves and traces to typed certificates, prove soundness and bounded
completeness, and bound the size of each intermediate machine input.
-/

@[expose] public section

section

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.WireSemantics

lemma encode_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  change (((a ++ b).map bitEncode).map delimit).flatten =
    ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten
  simp only [List.map_append, List.flatten_append]

lemma encode_injective {α : Type} [BitstringEncoding α] : Function.Injective (bitEncode (α := α)) :=
  fun _ _ h => Option.some.inj (by
    simpa only [bitDecode_bitEncode] using congrArg (bitDecode (α := α)) h)

lemma encode_empty_iff (x : List ℕ) : bitEncode x = [] ↔ x = [] := by
  change bitEncode x = bitEncode ([] : List ℕ) ↔ x = []
  exact ⟨fun h => encode_injective h, congrArg bitEncode⟩

lemma five {α : Type} {l : List α} (h : l.length = 5) :
    ∃ a b c d e, l = [a, b, c, d, e] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => simp at h
        | cons d l =>
          cases l with
          | nil => simp at h
          | cons e l =>
            have hl : l.length = 0 := by simp only [List.length_cons] at h; omega
            obtain rfl := List.length_eq_zero_iff.mp hl
            exact ⟨a, b, c, d, e, rfl⟩

private lemma decode_all {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome ↔ ∀ a ∈ xs, (f a).isSome := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, bind, Option.bind, ha]
    | some b =>
      have he : List.mapM f (a :: xs) = (List.mapM f xs).map (b :: ·) := by
        rw [List.mapM_cons, ha]
        cases xs.mapM f <;> rfl
      simp only [he, Option.isSome_map, ih, List.forall_mem_cons, ha, Option.isSome_some, true_and]

private lemma mapM_projection {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (j : ℕ) : (xs[j]?.bind f) = ys[j]? := by
  induction xs generalizing ys j with
  | nil =>
    have he : [] = ys := Option.some.inj h
    subst ys
    simp
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, bind, Option.bind, ha] at h
    | some b =>
      cases hb : xs.mapM f with
      | none => simp [List.mapM_cons, bind, Option.bind, ha, hb] at h
      | some bs =>
        have he : b :: bs = ys := by simpa [List.mapM_cons, bind, Option.bind, ha, hb] using h
        subst ys
        cases j with
        | zero => simpa using ha
        | succ j => simpa using ih hb j

private lemma all_decoded_five {fs : List (List Bool)} (h : fs.length = 5) :
    MoveRecord.allDecoded fs ↔ (fs.mapM (bitDecode (α := List ℕ))).isSome := by
  rw [decode_all]
  constructor
  · intro hh f hf
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hf
    have hj' : j < 5 := by omega
    have hk := hh ⟨j, hj'⟩
    exact (by simpa only [MoveRecord.rows, List.getElem?_eq_getElem hj, Option.getD_some, he]
      using hk)
  · intro hh j
    have hj : j.val < fs.length := by rw [h]; exact j.isLt
    simpa only [MoveRecord.rows, List.getElem?_eq_getElem hj, Option.getD_some] using
      hh fs[j.val] (List.getElem_mem hj)

private lemma decode_list_shape {α : Type} [BitstringEncoding α] {xs : List (List Bool)}
    {ys : List α} (h : xs.mapM bitDecode = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Option.some.inj h
    simp [← he]
  | cons a xs ih =>
    cases ha : bitDecode (α := α) a with
    | none => simp [List.mapM_cons, bind, Option.bind, ha] at h
    | some b =>
      cases hb : xs.mapM (bitDecode (α := α)) with
      | none => simp [List.mapM_cons, bind, Option.bind, ha, hb] at h
      | some bs =>
        have he : b :: bs = ys := by
          simpa [List.mapM_cons, bind, Option.bind, ha, hb] using h
        subst ys
        simp [ih hb]

private lemma bitfields {fs : List (List Bool)} {p : Pieces} (h : fs.length = 5)
    (hm : fs.mapM (bitDecode (α := List ℕ)) = some p.toWire) :
    MoveRecord.rowBits fs = fun s => bitEncode (match s with
      | .p => p.pre | .x => p.left | .m => p.middle | .y => p.right | .t => p.post) := by
  have key (j : Fin 5) : MoveRecord.rows fs j = p.toWire[j.val]? := by
    have hl : j.val < fs.length := by rw [h]; exact j.isLt
    have he := mapM_projection (bitDecode (α := List ℕ)) hm j.val
    simpa only [MoveRecord.rows, List.getElem?_eq_getElem hl, Option.getD_some, Option.bind_some]
      using he
  funext s
  rw [MoveRecord.rowBits, key]
  cases s <;> rfl

def parsePiece (raw : List Bool) : Option Pieces :=
  (bitDecode (α := PieceWire) raw).bind Pieces.ofWire

def advance (x : List ℕ) (p : Pieces) : Option (List ℕ) :=
  if x = p.before ∧ p.left ≠ [] ∧ p.right ≠ [] then some p.after else none

lemma move_agrees (x : List ℕ) (raw : List Bool) :
    MoveRecord.applyMove (bitEncode x) raw =
      (parsePiece raw).bind fun p => (advance x p).map bitEncode := by
  cases hf : FixedFrames.decode 5 raw with
  | none =>
    have hnone : parsePiece raw = none := by
      cases hp : parsePiece raw with
      | none => rfl
      | some p =>
        obtain ⟨rows, hr, hs⟩ := Option.bind_eq_some_iff.mp hp
        have hl : rows.length = 5 := by
          unfold Pieces.ofWire at hs
          split at hs <;> simp_all
        obtain ⟨fs, hf', _⟩ := FixedFrames.frames_of_bitDecode hr
        rw [hl, hf] at hf'
        cases hf'
    simp [MoveRecord.applyMove, hf, hnone]
  | some fs =>
    have hl := (FixedFrames.decode_iff.mp hf).1
    have hraw := FixedFrames.bitDecode_of_frames (α := List ℕ) hf
    cases hrows : fs.mapM (bitDecode (α := List ℕ)) with
    | none =>
      have hfail : ¬ MoveRecord.allDecoded fs := by
        rw [all_decoded_five hl, hrows]
        decide
      simp [MoveRecord.applyMove, hf, hfail, parsePiece, hraw, hrows]
    | some p =>
      have hlen : p.length = 5 := (decode_list_shape hrows).trans hl
      obtain ⟨a, b, c, d, e, rfl⟩ := five hlen
      let piece : Pieces := ⟨a, b, c, d, e⟩
      have hp : parsePiece raw = some piece := by
        simp [parsePiece, hraw, hrows, Pieces.ofWire, piece]
      have hAll : MoveRecord.allDecoded fs := (all_decoded_five hl).mpr (by simp [hrows])
      have hb := bitfields (p := piece) hl hrows
      have hBefore : RawBlockInterchange.before (MoveRecord.rowBits fs)
        = bitEncode piece.before := by
        rw [hb]
        simp only [RawBlockInterchange.before, Pieces.before, encode_append]
      have hAfter : RawBlockInterchange.after (MoveRecord.rowBits fs) = bitEncode piece.after := by
        rw [hb]
        simp only [RawBlockInterchange.after, Pieces.after, encode_append]
      have hLeft : MoveRecord.rowBits fs .x = bitEncode piece.left := by rw [hb]
      have hRight : MoveRecord.rowBits fs .y = bitEncode piece.right := by rw [hb]
      unfold MoveRecord.applyMove
      rw [hf, hp]
      simp only [Option.bind_some, hBefore, hAfter, hLeft, hRight, hAll, true_and]
      have heq : bitEncode x = bitEncode piece.before ↔ x = piece.before :=
        ⟨fun h => encode_injective h, congrArg bitEncode⟩
      have hguard : (bitEncode x = bitEncode piece.before ∧
          bitEncode piece.left ≠ [] ∧ bitEncode piece.right ≠ []) ↔
          (x = piece.before ∧ piece.left ≠ [] ∧ piece.right ≠ []) := by
        exact and_congr heq (and_congr (not_congr (encode_empty_iff _))
          (not_congr (encode_empty_iff _)))
      unfold advance
      by_cases h : x = piece.before ∧ piece.left ≠ [] ∧ piece.right ≠ []
      · rw [ite_eq_left h, ite_eq_left (hguard.mpr h)]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (hguard.mp hh))]
        rfl

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.WireSemantics

end

section

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.WireSemantics

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathWireSemantics

abbrev Bits := List Bool

def decodePath (raw : Bits) : Option (List Pieces) :=
  (bitDecode (α := PathWire) raw).bind (List.mapM Pieces.ofWire)

private lemma mapM_cons_option {α β : Type} (f : α → Option β) (a : α) (xs : List α) :
    (a :: xs).mapM f = (f a).bind fun b => (xs.mapM f).map (b :: ·) := by
  rw [List.mapM_cons]
  cases f a <;> cases xs.mapM f <;> rfl

private lemma mapM_bind_mapM {α β γ : Type} (xs : List α)
    (f : α → Option β) (g : β → Option γ) :
    (xs.mapM f).bind (List.mapM g) = xs.mapM (fun a => (f a).bind g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mapM_cons_option f, mapM_cons_option (fun a => (f a).bind g), ← ih]
    cases h : f a with
    | none => rfl
    | some b =>
      cases hx : xs.mapM f with
      | none => cases hg : g b <;> simp [hg]
      | some ys =>
        change (List.mapM g (b :: ys)) = (g b).bind fun c => (List.mapM g ys).map (c :: ·)
        exact mapM_cons_option g b ys

private lemma decode_frames (fs : List Bits) :
    decodePath ((fs.map delimit).flatten) = fs.mapM parsePiece := by
  unfold decodePath parsePiece
  have h : bitDecode (α := PathWire) ((fs.map delimit).flatten) =
      fs.mapM (bitDecode (α := PieceWire)) := by
    change (undelimitBlocks ((fs.map delimit).flatten)).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  rw [h]
  exact mapM_bind_mapM fs bitDecode Pieces.ofWire

private lemma verify_frames (x : List ℕ) (fs : List Bits) :
    PathMachine.verify (bitEncode x) ((fs.map delimit).flatten) =
      (fs.mapM parsePiece).bind fun cs =>
        (checkPieces x cs).map fun y => (bitEncode y, cs.length) := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    change PathMachine.verify (bitEncode x) (delimit f ++ (fs.map delimit).flatten) = _
    rw [PathMachine.verify_cons, move_agrees, mapM_cons_option]
    cases hf : parsePiece f with
    | none => rfl
    | some p =>
      cases hs : fs.mapM parsePiece with
      | none =>
        have hh : ∀ y : List ℕ, PathMachine.verify (bitEncode y) ((fs.map delimit).flatten)
          = none := by
          intro y
          rw [ih, hs]
          rfl
        cases ha : advance x p with
        | none => simp [ha]
        | some t => simp [ha, hh t]
      | some ps =>
        have hdec := ih
        simp only [hs, Option.bind_some] at hdec
        change (((advance x p).map (bitEncode (α := List ℕ))).bind fun a =>
          (PathMachine.verify a ((fs.map delimit).flatten)).map fun (y, k) => (y, k+1)) =
          (checkPieces x (p :: ps)).map fun y => (bitEncode y, ps.length+1)
        by_cases h : x = p.before ∧ p.left ≠ [] ∧ p.right ≠ []
        · rw [show advance x p = some p.after from ite_eq_left h,
            Option.map_some, Option.bind_some, hdec, checkPieces, ite_eq_left h]
          cases checkPieces p.after ps <;> rfl
        · rw [show advance x p = none from ite_eq_right h, checkPieces, ite_eq_right h]
          rfl

lemma verify_agrees (x : List ℕ) (trace : Bits) :
    PathMachine.verify (bitEncode x) trace = (decodePath trace).bind fun cs =>
      (checkPieces x cs).map fun y => (bitEncode y, cs.length) := by
  cases h : undelimitBlocks trace with
  | none =>
    have hdec : bitDecode (α := PathWire) trace = none := by
      change (undelimitBlocks trace).bind (List.mapM bitDecode) = none
      rw [h]
      rfl
    simp only [PathMachine.verify, h, decodePath, hdec]
    rfl
  | some fs =>
    rw [blocks_decode_sound h, decode_frames]
    exact verify_frames x fs

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.PathWireSemantics

end

section

open MetaMathlibExt.BitstringEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineSpec

abbrev Bits := List Bool

def traces (p : CertificatePrepare.PathBits) : PathSequence.Traces
  | .center => p.1
  | .target i => InstanceNormalize.slots p.2.1 p.2.2.1 p.2.2.2 i

def targets (a b c : List ℕ) : PathSequence.Targets :=
  InstanceNormalize.slots (bitEncode a) (bitEncode b) (bitEncode c)

-- All four stages are total on raw inputs. A successful path sequence exposes
-- the number of charged moves, which is compared with the binary threshold.
def check (x w : Bits) : Bool :=
  match InstanceNormalize.decode x, CertificatePrepare.decode w with
  | some (a, b, c, t), some (seed, p) =>
    match PathSequence.verify (bitEncode seed) (traces p) (targets a b c) with
    | none => false
    | some n => decide (n ≤ t)
  | _, _ => false

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineSpec

end

section

open Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineSpec

private lemma normalized_slots {rows : Bits} {fs : List Bits} {a b c : List ℕ}
    (hf : FixedFrames.decode 3 rows = some fs)
    (hd : InstanceNormalize.rowsDecode (InstanceNormalize.fields fs) = some (a, b, c)) :
    (bitEncode a).length ≤ 3 * rows.length ∧ (bitEncode b).length ≤ 3 * rows.length ∧
      (bitEncode c).length ≤ 3 * rows.length := by
  unfold InstanceNormalize.rowsDecode at hd
  obtain ⟨a', ha, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨b', hb, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨c', hc, h⟩ := Option.map_eq_some_iff.mp hd
  rcases Prod.mk.inj h with ⟨rfl, hh⟩
  rcases Prod.mk.inj hh with ⟨rfl, rfl⟩
  have hlen := (FixedFrames.decode_iff.mp hf).1
  have hbnd (i : Fin 3) : (InstanceNormalize.fields fs i).length ≤ rows.length := by
    have hi : i.val < fs.length := by rw [hlen]; exact i.isLt
    apply FixedFrames.frame_size_le hf
    rw [InstanceNormalize.fields, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  refine ⟨(decoded_list_nat_encode_length_le ha).trans ?_,
    (decoded_list_nat_encode_length_le hb).trans ?_,
    (decoded_list_nat_encode_length_le hc).trans ?_⟩ <;>
    exact Nat.mul_le_mul_left 3 (hbnd _)

lemma instance_size {x : Bits} {a b c : List ℕ} {t : ℕ}
    (h : InstanceNormalize.decode x = some (a, b, c, t)) :
    (bitEncode a).length + (bitEncode b).length + (bitEncode c).length ≤ 9 * x.length ∧
      (encodeNat t).length ≤ x.length + 1 := by
  unfold InstanceNormalize.decode at h
  obtain ⟨⟨rows, limit⟩, hraw, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a', b', c'⟩, hd, h⟩ := Option.map_eq_some_iff.mp h
  have he : a' = a ∧ b' = b ∧ c' = c ∧ decodeNat limit = t := by
    simpa only [Prod.mk.injEq] using h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hl := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hraw)
  simp only [List.length_append, length_delimit] at hl
  obtain ⟨ha, hb, hc⟩ := normalized_slots hf hd
  have ht := length_normalizeNat_le limit
  rw [normalizeNat_eq_encode_decode] at ht
  dsimp only at ha hb hc hl
  omega

lemma trace_sizes {w : Bits} {seed : List ℕ} {p : CertificatePrepare.PathBits}
    (h : CertificatePrepare.decode w = some (seed, p)) :
    (p.1).length + p.2.1.length + p.2.2.1.length + p.2.2.2.length ≤ w.length ∧
    (bitEncode seed).length ≤ 3 * w.length := by
  obtain ⟨u, v, s, t⟩ := p
  change u.length + v.length + s.length + t.length ≤ w.length ∧
    (bitEncode seed).length ≤ 3 * w.length
  obtain ⟨raw, hwire, hd, _⟩ := (CertificatePrepare.decode_iff w seed u v s t).mp h
  have hl := congrArg List.length hwire
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.length_append,
    length_delimit, List.length_nil] at hl
  have he := decoded_list_nat_encode_length_le hd
  omega

lemma sequence_size {x w : Bits} {a b c : List ℕ} {t : ℕ} {seed : List ℕ}
    {p : CertificatePrepare.PathBits} (hx : InstanceNormalize.decode x = some (a, b, c, t))
    (hw : CertificatePrepare.decode w = some (seed, p)) :
    PathSequence.inputSize (bitEncode seed) (traces p) (targets a b c)
      ≤ 9 * (x.length+w.length) := by
  have ha := (instance_size hx).1
  obtain ⟨hp, hs⟩ := trace_sizes hw
  change (bitEncode seed).length + p.1.length + p.2.1.length + p.2.2.1.length + p.2.2.2.length +
    (bitEncode a).length + (bitEncode b).length + (bitEncode c).length ≤ _
  omega

lemma budget_tokens {w : Bits} {seed : List ℕ} {p : CertificatePrepare.PathBits}
    (hw : CertificatePrepare.decode w = some (seed, p)) {a b c : List ℕ} {k : ℕ}
    (hs : PathSequence.verify (bitEncode seed) (traces p) (targets a b c) = some k) : k
      ≤ w.length := by
  have ht := PathSequence.verify_count_le hs
  change k ≤ p.2.1.length + p.2.2.1.length + p.2.2.2.length at ht
  have hh := (trace_sizes hw).1
  omega

lemma cert_budget_mono {n m : ℕ} (h : n ≤ m) : CertificatePrepare.budget n
  ≤ CertificatePrepare.budget m := by
  have h0 : 3*n+1 ≤ 3*m+1 := by omega
  have h1 : (3*n+1)^2 ≤ (3*m+1)^2 := Nat.pow_le_pow_left h0 _
  have h2 : CertificatePrepare.seedCost (3*n) ≤ CertificatePrepare.seedCost (3*m) := by
    unfold CertificatePrepare.seedCost
    omega
  have h3 := Nat.mul_le_mul_left CertificatePrepare.gain h2
  unfold CertificatePrepare.budget
  omega

lemma seq_budget_mono {n m : ℕ} (h : n ≤ m) : PathSequence.budget n ≤ PathSequence.budget m := by
  have h0 : 500*(n+1) ≤ 500*(m+1) := by omega
  have h1 := Nat.mul_le_mul h h0
  unfold PathSequence.budget
  change 4*(n*(500*(n+1))+1)+12*n+12 ≤ 4*(m*(500*(m+1))+1)+12*m+12
  omega

noncomputable def machineBudget (n : ℕ) : ℕ :=
  (17*n+14) + CertificatePrepare.budget n + PathSequence.budget (9*n) + (713*n+309)

noncomputable def machinePolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  Polynomial.C 17 * X + Polynomial.C 14 + CertificatePrepare.budgetPoly +
    PathSequence.budgetPoly.comp (Polynomial.C 9 * X) + Polynomial.C 713 * X + Polynomial.C 309

@[simp] lemma eval_machinePolynomial (n : ℕ) : machinePolynomial.eval n = machineBudget n := by
  simp [machinePolynomial, machineBudget, Polynomial.eval_comp, Nat.add_assoc]

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineSpec

end

section

/- Semantic adequacy of the assembled raw Boolean verifier. No machine
composition or time-computability obligation is used here. -/
namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineAdequacy

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness

abbrev Bits := List Bool

private theorem path_of_success {row : List Nat} {trace last : Bits} {k : Nat}
    (h : PathMachine.verify (bitEncode row) trace = some (last, k)) :
    ∃ ps out, PathWireSemantics.decodePath trace = some ps ∧ checkPieces row ps = some out ∧
      bitEncode out = last ∧ ps.length = k := by
  rw [PathWireSemantics.verify_agrees] at h
  obtain ⟨ps, hps, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out, ho, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ps, out, hps, ho, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

private theorem charged_path_of_success {row target : List Nat} {trace : Bits} {k : Nat}
    (h : PathSequence.charge (bitEncode row) trace (bitEncode target) = some k) :
    ∃ ps, PathWireSemantics.decodePath trace = some ps ∧ checkPieces row ps = some target ∧
      ps.length = k := by
  unfold PathSequence.charge at h
  obtain ⟨⟨last, m⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases he : last = bitEncode target
  · have hm : m = k := by simpa [he] using h
    obtain ⟨ps, out, hps, ho, hbits, hlen⟩ := path_of_success hv
    have hout : out = target := WireSemantics.encode_injective (hbits.trans he)
    subst out
    exact ⟨ps, hps, ho, hlen.trans hm⟩
  · simp [he] at h

private theorem charges_cons {row : Bits} {p : PathSequence.Traces} {d : PathSequence.Targets}
    {i : Fin 3} {is : List (Fin 3)} {n : Nat} :
    PathSequence.charges row p d (i :: is) = some n ↔ ∃ k m,
      PathSequence.charge row (p (.target i)) (d i) = some k ∧
      PathSequence.charges row p d is = some m ∧ k + m = n := by
  change ((PathSequence.charge row (p (.target i)) (d i)).bind fun k =>
    (PathSequence.charges row p d is).map (k + ·)) = some n ↔ _
  constructor
  · intro h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm, h⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k, m, hk, hm, h⟩
  · rintro ⟨k, m, hk, hm, rfl⟩
    simp only [hk, hm, Option.bind_some, Option.map_some]

private theorem charges_three {row : Bits} {p : PathSequence.Traces} {d : PathSequence.Targets}
    {n : Nat} : PathSequence.charges row p d [0, 1, 2] = some n ↔ ∃ k₁ k₂ k₃,
      PathSequence.charge row (p (.target 0)) (d 0) = some k₁ ∧
      PathSequence.charge row (p (.target 1)) (d 1) = some k₂ ∧
      PathSequence.charge row (p (.target 2)) (d 2) = some k₃ ∧ k₁ + k₂ + k₃ = n := by
  constructor
  · intro h
    obtain ⟨k₁, m₁, h₁, hr₁, he₁⟩ := charges_cons.mp h
    obtain ⟨k₂, m₂, h₂, hr₂, he₂⟩ := charges_cons.mp hr₁
    obtain ⟨k₃, m₃, h₃, hr₃, he₃⟩ := charges_cons.mp hr₂
    have hz : m₃ = 0 := Option.some.inj hr₃.symm
    exact ⟨k₁, k₂, k₃, h₁, h₂, h₃, by omega⟩
  · rintro ⟨k₁, k₂, k₃, h₁, h₂, h₃, hsum⟩
    exact charges_cons.mpr ⟨k₁, k₂ + k₃, h₁,
      charges_cons.mpr ⟨k₂, k₃, h₂, charges_cons.mpr ⟨k₃, 0, h₃, rfl, Nat.add_zero _⟩, rfl⟩,
      by omega⟩

private theorem prepared_seed {w : Bits} {seed : List Nat} {p : CertificatePrepare.PathBits}
    (h : CertificatePrepare.decode w = some (seed, p)) : seed = List.range' 1 seed.length := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨_, _, _, hs⟩ := (CertificatePrepare.decode_iff w seed a b c d).mp h
  exact hs

private theorem sequence_fits {seed a b c : List Nat} {p : CertificatePrepare.PathBits}
    {k t : Nat} (hs : seed = List.range' 1 seed.length)
    (h : PathSequence.verify (bitEncode seed) (MachineSpec.traces p) (MachineSpec.targets a b c)
      = some k)
    (ht : k ≤ t) : ∃ cert : Certificate, cert.Fits a b c t := by
  unfold PathSequence.verify at h
  obtain ⟨⟨last, free⟩, h₀, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨toCenter, center, _, hCenter, hbytes, _⟩ := path_of_success h₀
  subst last
  obtain ⟨k₁, k₂, k₃, h₁, h₂, h₃, hcost⟩ := charges_three.mp hp
  obtain ⟨toFirst, _, ha, hla⟩ := charged_path_of_success (target := a) h₁
  obtain ⟨toSecond, _, hb, hlb⟩ := charged_path_of_success (target := b) h₂
  obtain ⟨toThird, _, hc, hlc⟩ := charged_path_of_success (target := c) h₃
  refine ⟨⟨seed, toCenter, toFirst, toSecond, toThird⟩, hs, center, hCenter, ha, hb, hc, ?_⟩
  change toFirst.length + toSecond.length + toThird.length ≤ t
  omega

/- Every accepting raw execution of the assembled Boolean check is a yes
instance of the exact stock three-row block-interchange median language. -/
theorem sound {x w : Bits} (h : MachineSpec.check x w = true) :
    language (.moves .blockInterchange) .median (some 3) x = true := by
  cases hx : InstanceNormalize.decode x with
  | none => simp [MachineSpec.check, hx] at h
  | some it =>
    obtain ⟨a, b, c, t⟩ := it
    cases hw : CertificatePrepare.decode w with
    | none => simp [MachineSpec.check, hx, hw] at h
    | some parsed =>
      obtain ⟨seed, p⟩ := parsed
      cases hv : PathSequence.verify (bitEncode seed) (MachineSpec.traces p) (MachineSpec.targets
        a b c) with
      | none => simp [MachineSpec.check, hx, hw, hv] at h
      | some k =>
        have ht : k ≤ t := by simpa [MachineSpec.check, hx, hw, hv] using h
        obtain ⟨cert, hfit⟩ := sequence_fits (prepared_seed hw) hv ht
        have hdec := (InstanceNormalize.decode_eq_some_iff x a b c t).mp hx
        simpa only [language, hdec] using fits_sound hfit

abbrev pathBits (ps : List Pieces) : Bits := bitEncode (ps.map Pieces.toWire)

def certPaths (w : Certificate) : CertificatePrepare.PathBits :=
  (pathBits w.toCenter, pathBits w.toFirst, pathBits w.toSecond, pathBits w.toThird)

private theorem encode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  change delimit (bitEncode a) ++ [] = _
  exact List.append_nil _

private theorem prepare_encoded (w : Certificate) (hs : w.seed = List.range' 1 w.seed.length) :
    CertificatePrepare.decode (encodeCert w) = some (w.seed, certPaths w) := by
  apply (CertificatePrepare.decode_iff (encodeCert w) w.seed (pathBits w.toCenter)
    (pathBits w.toFirst) (pathBits w.toSecond) (pathBits w.toThird)).mpr
  refine ⟨bitEncode w.seed, ?_, bitDecode_bitEncode _, hs⟩
  have hp : bitEncode ([[w.seed]] : PathWire) = delimit (delimit (bitEncode w.seed)) := by
    rw [encode_singleton, encode_singleton]
  change ([bitEncode ([[w.seed]] : PathWire), pathBits w.toCenter, pathBits w.toFirst,
    pathBits w.toSecond, pathBits w.toThird].map delimit).flatten = _
  rw [hp]

private theorem verify_encoded {row last : List Nat} {ps : List Pieces}
    (h : checkPieces row ps = some last) :
    PathMachine.verify (bitEncode row) (pathBits ps) = some (bitEncode last, ps.length) := by
  rw [PathWireSemantics.verify_agrees, PathWireSemantics.decodePath, bitDecode_bitEncode,
    Option.bind_some, pieces_map_roundtrip, Option.bind_some, h, Option.map_some]

private theorem charge_encoded {row target : List Nat} {ps : List Pieces}
    (h : checkPieces row ps = some target) :
    PathSequence.charge (bitEncode row) (pathBits ps) (bitEncode target) = some ps.length := by
  simp only [PathSequence.charge, verify_encoded h, Option.bind_some, ite_true]

private theorem check_encoded {x : Bits} {a b c : List Nat} {t : Nat} {cert : Certificate}
    (hx : bitDecode (α := Instance) x = some ([a, b, c], t)) (hc : cert.Fits a b c t) :
    MachineSpec.check x (encodeCert cert) = true := by
  have hInst := (InstanceNormalize.decode_eq_some_iff x a b c t).mpr hx
  have hPrep := prepare_encoded cert hc.1
  obtain ⟨_, center, h₀, h₁, h₂, h₃, hcount⟩ := hc
  have hCharges : PathSequence.charges (bitEncode center) (MachineSpec.traces (certPaths cert))
      (MachineSpec.targets a b c) [0, 1, 2] =
      some (cert.toFirst.length + cert.toSecond.length + cert.toThird.length) :=
    charges_three.mpr ⟨_, _, _, charge_encoded h₁, charge_encoded h₂, charge_encoded h₃, rfl⟩
  have hCenter : PathMachine.verify (bitEncode cert.seed) (MachineSpec.traces (certPaths cert)
    .center) =
      some (bitEncode center, cert.toCenter.length) := verify_encoded h₀
  have hSeq : PathSequence.verify (bitEncode cert.seed) (MachineSpec.traces (certPaths cert))
      (MachineSpec.targets a b c) = some (cert.toFirst.length + cert.toSecond.length +
        cert.toThird.length) := by
    simp only [PathSequence.verify, hCenter, Option.bind_some, hCharges]
  simpa only [MachineSpec.check, hInst, hPrep, hSeq, decide_eq_true_eq] using hcount

private theorem triple_of_length {α : Type} (rows : List α) (h : rows.length = 3) :
    ∃ a b c, rows = [a, b, c] := by
  rcases rows with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> simp_all

/- Every yes-instance has an accepting raw word of the cubic witness bound. -/
theorem complete {x : Bits} (h : language (.moves .blockInterchange) .median (some 3) x = true) :
    ∃ w : Bits, w.length ≤ 1000 * (x.length + 1)^3 ∧ MachineSpec.check x w = true := by
  cases hx : bitDecode (α := Instance) x with
  | none => simp [language, hx] at h
  | some it =>
    obtain ⟨rows, t⟩ := it
    have ha : accepts (.moves .blockInterchange) .median (some 3) (rows, t) = true := by
      simpa only [language, hx] using h
    have hlen : rows.length = 3 := by
      simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ha
      exact ha.1.2
    obtain ⟨a, b, c, rfl⟩ := triple_of_length rows hlen
    obtain ⟨cert, hfit, hshort⟩ := fits_complete ha
    have hsize := certificate_bits hfit hshort
    have hrow := first_row_latent_size hx
    refine ⟨encodeCert cert, ?_, check_encoded hx hfit⟩
    exact hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

/- The witness equivalence in the exact form used by `ComplexityTheory.NP`. -/
theorem bounded_witness_iff (x : Bits) :
    language (.moves .blockInterchange) .median (some 3) x = true ↔
      ∃ w : Bits, w.length ≤ 1000 * (x.length + 1)^3 ∧ MachineSpec.check x w = true :=
  ⟨complete, fun ⟨_, _, h⟩ => sound h⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MachineAdequacy

end
