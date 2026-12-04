/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Init
public import MathlibExt.Data.BitEncoding
import MathlibExt.Data.Nat.BitEncodingLaws

/-!
# Order-zero Exp-Golomb codes

The unsigned code for `n` is the Elias gamma code for `n + 1`, with the most
significant bit first. The decoder returns the value and the unread suffix.
The signed decoder uses the number order `0, 1, -1, 2, -2, …`.

Copied from the formalization of ITU-T H.264 §9.1 and H.265 §9.2,
including the unsigned and signed interpretations in Tables 9-2 and 9-3.
-/

namespace Cslib.Encoding.ExpGolomb

@[expose] public section

private theorem foldl_bits (l : List Bool) (acc : Nat) :
    l.foldl (fun v b => 2 * v + b.toNat) acc = acc * 2 ^ l.length + Nat.ofBitsBE l := by
  induction l generalizing acc with
  | nil =>
    change acc = acc * 1 + 0
    rw [Nat.mul_one, Nat.add_zero]
  | cons b l ih =>
    rw [List.foldl_cons, ih, Nat.ofBitsBE_cons, List.length_cons, Nat.pow_succ, Nat.add_mul,
      Nat.mul_comm 2 acc, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ l.length), Nat.add_assoc]

-- Decode the halves separately above the cutoff to bound recursion depth.
-- Export the executable bodies under their private names for reduction through the public codec.
set_option backward.privateInPublic true in
private def valueBE : (fuel len : Nat) → List Bool → Nat
  | 0, _, l => l.foldl (fun v b => 2 * v + b.toNat) 0
  | fuel + 1, len, l =>
    if len < 64 then l.foldl (fun v b => 2 * v + b.toNat) 0
    else
      match l.splitAt (len / 2) with
      | (a, b) => valueBE fuel (len / 2) a <<< (len - len / 2) ||| valueBE fuel (len - len / 2) b

private theorem valueBE_eq : ∀ (fuel len : Nat) (l : List Bool), l.length = len →
    valueBE fuel len l = Nat.ofBitsBE l := by
  intro fuel
  induction fuel with
  | zero =>
    intro len l _
    rw [valueBE, foldl_bits, Nat.zero_mul, Nat.zero_add]
  | succ fuel ih =>
    intro len l hl
    rw [valueBE]
    split
    · rw [foldl_bits, Nat.zero_mul, Nat.zero_add]
    · rw [List.splitAt_eq]
      dsimp only
      have hlt : Nat.ofBitsBE (l.drop (len / 2)) < 2 ^ (len - len / 2) := by
        have := Nat.ofBitsBE_lt (l.drop (len / 2))
        rwa [List.length_drop, hl] at this
      rw [ih (len / 2) (l.take (len / 2)) (by rw [List.length_take]; omega),
        ih (len - len / 2) (l.drop (len / 2)) (by rw [List.length_drop]; omega),
        ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
      conv =>
        rhs
        rw [← List.take_append_drop (len / 2) l]
      rw [Nat.ofBitsBE_append, List.length_drop, hl]

set_option backward.privateInPublic true in
private def readBits (n : Nat) (bs : List Bool) : Option (Nat × List Bool) :=
  match bs.splitAt n with
  | (pre, rest) => if pre.length = n then some (valueBE (Nat.log2 n) n pre, rest) else none

private theorem readBits_eq_spec (n : Nat) (bs : List Bool) :
    readBits n bs = if n ≤ bs.length then some (Nat.ofBitsBE (bs.take n), bs.drop n) else none := by
  rw [readBits, List.splitAt_eq]
  dsimp only
  by_cases h : n ≤ bs.length
  · have hl : (bs.take n).length = n := by
      rw [List.length_take]
      omega
    rw [ite_eq_left hl, ite_eq_left h, valueBE_eq _ _ _ hl]
  · rw [ite_eq_right (by rw [List.length_take]; omega), ite_eq_right h]

set_option backward.privateInPublic true in
private def leadingZerosAux (k : Nat) : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: bs => some (k, bs)
  | false :: bs => leadingZerosAux (k + 1) bs

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Count the zero bits before the first one and return the suffix after that one.
Return `none` if the input ends before a one is found. -/
def leadingZeros (bs : List Bool) : Option (Nat × List Bool) := leadingZerosAux 0 bs

private theorem leadingZeros_go (k : Nat) (bs : List Bool) :
    leadingZerosAux k bs = (leadingZeros bs).map fun p => (p.1 + k, p.2) := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => exact (congrArg some (Prod.ext (Nat.zero_add k).symm rfl))
    | false =>
      change leadingZerosAux (k + 1) bs = (leadingZerosAux 1 bs).map fun p => (p.1 + k, p.2)
      rw [ih (k + 1), ih 1, Option.map_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega

/-- An empty input has no one bit to end the zero run. -/
theorem leadingZeros_nil : leadingZeros [] = none := rfl

/-- A leading one consumes just that bit. -/
theorem leadingZeros_cons_true (bs : List Bool) : leadingZeros (true :: bs) = some (0, bs) := rfl

/-- A leading zero adds one to a successful scan of the remaining bits. -/
theorem leadingZeros_cons_false (bs : List Bool) :
    leadingZeros (false :: bs) = (leadingZeros bs).map fun p => (p.1 + 1, p.2) :=
  leadingZeros_go 1 bs

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Decode the first unsigned Exp-Golomb codeword, returning the decoded value `2 ^ lz - 1 + value(payload)` and the unread suffix.
Return `none` if the delimiter or any required payload bit is missing. -/
def decodeUnsigned (bs : List Bool) : Option (Nat × List Bool) :=
  match leadingZeros bs with
  | none => none
  | some (lz, rest) => (readBits lz rest).map (fun p => (2 ^ lz - 1 + p.1, p.2))

/-- After the first one bit, use the next `lz` bits as a big-endian payload and leave the
remaining bits unread, where `lz` is the number of leading zeros. The decoded value is `2 ^ lz - 1 + value(payload)`. Decoding returns `none` if
the delimiter or the full payload is missing. -/
theorem decodeUnsigned_eq_spec (bs : List Bool) :
    decodeUnsigned bs =
      match leadingZeros bs with
      | none => none
      | some (lz, rest) =>
        if lz ≤ rest.length then
          some (2 ^ lz - 1 + Nat.ofBitsBE (rest.take lz), rest.drop lz)
        else none := by
  unfold decodeUnsigned
  cases leadingZeros bs with
  | none => rfl
  | some p =>
    obtain ⟨lz, rest⟩ := p
    simp only [readBits_eq_spec]
    split <;> rfl

/-- Interpret a code number as a signed value, in the order `0, 1, -1, 2, -2, …`. -/
def signedOfCodeNum (k : Nat) : Int :=
  if k % 2 = 1 then ((k + 1) / 2 : Nat) else -((k / 2 : Nat) : Int)

/-- Decode the first signed Exp-Golomb codeword and return the unread suffix. -/
def decodeSigned (bs : List Bool) : Option (Int × List Bool) :=
  (decodeUnsigned bs).map (fun p => (signedOfCodeNum p.1, p.2))

-- Encode the high and low halves separately above the cutoff.
set_option backward.privateInPublic true in
private def toBitsBEHalving : (fuel w n : Nat) → List Bool
  | 0, w, n => Nat.toBitsBE w n
  | fuel + 1, w, n =>
    if w < 64 then Nat.toBitsBE w n
    else
      toBitsBEHalving fuel (w - w / 2) (n >>> (w / 2)) ++
        toBitsBEHalving fuel (w / 2) (n % 2 ^ (w / 2))

private theorem toBitsBEHalving_eq :
    ∀ (fuel w n : Nat), toBitsBEHalving fuel w n = Nat.toBitsBE w n := by
  intro fuel
  induction fuel with
  | zero =>
    intro w n
    rfl
  | succ fuel ih =>
    intro w n
    rw [toBitsBEHalving]
    split
    · rfl
    · rw [ih, ih, Nat.toBitsBE_mod, ← Nat.toBitsBE_add, Nat.sub_add_cancel (Nat.div_le_self w 2)]

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Encode a natural number as `Nat.log2 (n + 1)` zeros followed by the minimal-width
big-endian expansion of `n + 1`. -/
def encodeUnsigned (n : Nat) : List Bool :=
  List.replicate (Nat.log2 (n + 1)) false ++
    toBitsBEHalving (Nat.log2 (Nat.log2 (n + 1) + 1)) (Nat.log2 (n + 1) + 1) (n + 1)

/-- The executable encoder equals the fixed-width bit encoding with a zero prefix. -/
theorem encodeUnsigned_eq_spec (n : Nat) :
    encodeUnsigned n = List.replicate (Nat.log2 (n + 1)) false ++
      Nat.toBitsBE (Nat.log2 (n + 1) + 1) (n + 1) := by
  rw [encodeUnsigned, toBitsBEHalving_eq]

/-- A successful zero scan consumes exactly the zeros and the first one. -/
theorem leadingZeros_length :
    ∀ (bs : List Bool) (lz : Nat) (r : List Bool), leadingZeros bs = some (lz, r) →
      bs.length = r.length + lz + 1 := by
  intro bs
  induction bs with
  | nil =>
    intro lz r h
    simp [leadingZeros_nil] at h
  | cons b bs ih =>
    intro lz r h
    cases b with
    | true =>
      simp only [leadingZeros_cons_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | false =>
      rw [leadingZeros_cons_false] at h
      cases hl : leadingZeros bs with
      | none =>
        rw [hl] at h
        simp at h
      | some p =>
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := ih p.1 p.2 hl
        simp only [List.length_cons]
        omega

/-- An unsigned decode with `lz` leading zeros consumes `2 * lz + 1` bits and returns a
value between `2 ^ lz - 1` and `2 ^ (lz + 1) - 2`, inclusive. -/
theorem decodeUnsigned_bounds (bs : List Bool) (v : Nat) (r : List Bool) (h : decodeUnsigned bs = some (v, r)) :
    ∃ lz, 2 ^ lz - 1 ≤ v ∧ v + 2 ≤ 2 ^ (lz + 1) ∧ bs.length = r.length + 2 * lz + 1 := by
  unfold decodeUnsigned at h
  cases hl : leadingZeros bs with
  | none =>
    rw [hl] at h
    simp at h
  | some p =>
    rw [hl] at h
    obtain ⟨lz, rest⟩ := p
    simp only at h
    rw [readBits_eq_spec] at h
    by_cases hr : lz ≤ rest.length
    · rw [ite_eq_left hr] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨lz, Nat.le_add_right _ _, ?_, ?_⟩
      · have hv := Nat.ofBitsBE_lt (rest.take lz)
        rw [List.length_take, Nat.min_eq_left hr] at hv
        have h1 : 1 ≤ 2 ^ lz := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      · have := leadingZeros_length bs lz rest hl
        simp only [List.length_drop]
        omega
    · rw [ite_eq_right hr] at h
      simp at h

/-- A block of `k` zeros followed by a one makes the scan return `k` and the suffix. -/
theorem leadingZeros_replicate (k : Nat) (r : List Bool) :
    leadingZeros (List.replicate k false ++ true :: r) = some (k, r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, leadingZeros_cons_false, ih, Option.map_some]

/-- The unsigned code is self-delimiting: decoding consumes the codeword and returns any
appended suffix verbatim. -/
theorem decodeUnsigned_encodeUnsigned (n : Nat) (rest : List Bool) :
    decodeUnsigned (encodeUnsigned n ++ rest) = some (n, rest) := by
  have hb1 : 2 ^ Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
  have hb2 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
  rw [encodeUnsigned_eq_spec]
  generalize Nat.log2 (n + 1) = L at hb1 hb2 ⊢
  -- The leading bit of the `L + 1`-bit encoding of `n + 1` is its bit `L`, which is set.
  have htop : Nat.toBitsBE (L + 1) (n + 1) = true :: Nat.toBitsBE L (n + 1) := by
    rw [Nat.toBitsBE, List.ofFn_succ, Nat.toBitsBE]
    refine congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun i => ?_))
    · change (n + 1).testBit L = true
      have hp : 0 < 2 ^ L := Nat.two_pow_pos L
      rw [Nat.pow_succ] at hb2
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ L) (m := n + 1) (by omega) (by omega)]
      rfl
    · rw [Fin.val_succ]
      congr 1
      omega
  rw [htop, List.append_assoc, List.cons_append]
  unfold decodeUnsigned
  rw [leadingZeros_replicate]
  simp only
  rw [readBits_eq_spec]
  have hge : L ≤ (Nat.toBitsBE L (n + 1)).length := (Nat.length_toBitsBE L (n + 1)).ge
  have hle : (Nat.toBitsBE L (n + 1)).length ≤ L := (Nat.length_toBitsBE L (n + 1)).le
  have hlen : L ≤ (Nat.toBitsBE L (n + 1) ++ rest).length := by
    rw [List.length_append]
    omega
  rw [ite_eq_left hlen, List.take_append_of_le_length hge, List.take_of_length_le hle,
    List.drop_append_of_le_length hge, List.drop_of_length_le hle, List.nil_append,
    Nat.ofBitsBE_toBitsBE, Option.map_some]
  have hmod : (n + 1) % 2 ^ L = n + 1 - 2 ^ L := by
    rw [Nat.pow_succ] at hb2
    rw [Nat.mod_eq_sub_mod hb1, Nat.mod_eq_of_lt (by omega)]
  rw [hmod, show 2 ^ L - 1 + (n + 1 - 2 ^ L) = n by omega]

end

end Cslib.Encoding.ExpGolomb
