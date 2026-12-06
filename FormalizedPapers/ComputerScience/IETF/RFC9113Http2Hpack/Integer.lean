/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/HPACKDecodeBuffer.cpp` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# HPACK integer representation (RFC 7541 §5.1)

`Spec.decodeInt` is the §5.1 decoding pseudocode over unbounded naturals; §5.1 lets an
implementation reject encodings beyond its own value or octet-length limits, which
`Spec.decodeIntLimited` applies. `Model.decodeInteger` transcribes
`HPACKDecodeBuffer::decodeInteger` with its `uint64_t` accumulator and factor and its `uint32_t`
exponent. The cursor and the `remainingBytes_` counter are abstracted as the list of unread
octets: `remainingBytes_ == 0` is the empty list.
-/

set_option autoImplicit false

namespace ProxygenH2

universe u v

/-- Decidable equality on `Except`, for `decide` in proofs and kernel-checked examples. It is not a
global instance; a module that needs it enables it with `attribute [local instance]`. -/
@[instance_reducible]
def decEqExcept {ε : Type u} {α : Type v} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error a, .error b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

attribute [local instance] decEqExcept

/-- The `HPACK::DecodeError` values the modeled decoder paths return (HPACKConstants.h:76-92). -/
inductive DecodeError where
  | invalidIndex
  | integerOverflow
  | invalidTableSize
  | headersTooLarge
  | bufferUnderflow
  | literalTooLarge
  deriving DecidableEq, Repr

namespace Spec

/-- §5.1 continuation octets: `I := I + (B & 127) * 2^M`, `M := M + 7`, while `B & 128 = 128`. -/
def decodeIntTail : List UInt8 → Nat → Nat → Option (Nat × List UInt8)
  | [], _, _ => none
  | b :: bs, i, m =>
    if b.toNat < 128 then some (i + b.toNat % 128 * 2 ^ m, bs)
    else decodeIntTail bs (i + b.toNat % 128 * 2 ^ m) (m + 7)

/-- §5.1 decoding of an integer with an `n`-bit prefix (`1 ≤ n ≤ 8`); values are unbounded. -/
def decodeInt (n : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs =>
    if b.toNat % 2 ^ n < 2 ^ n - 1 then some (b.toNat % 2 ^ n, bs)
    else decodeIntTail bs (2 ^ n - 1) 0

/-- An implementation's limits on integer value and encoded length (§5.1, last paragraph). -/
structure IntLimit where
  /-- The largest value accepted. -/
  maxValue : Nat
  /-- The longest encoding accepted, in octets. -/
  maxOctets : Nat

/-- §5.1 decoding where encodings exceeding the implementation limits are decoding errors. -/
def decodeIntLimited (lim : IntLimit) (n : Nat) (bs : List UInt8) : Option (Nat × List UInt8) :=
  match decodeInt n bs with
  | some (v, rest) =>
    if v ≤ lim.maxValue ∧ bs.length - rest.length ≤ lim.maxOctets then some (v, rest) else none
  | none => none

end Spec

namespace Model

/-- `std::numeric_limits<uint64_t>::max()`. -/
def u64max : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `HPACK::NBIT_MASKS[nbit]` (HPACKConstants.h:62-72). -/
def nbitMask (nbit : Nat) : UInt8 := UInt8.ofNat (2 ^ nbit - 1)

/-- The `do { ... } while (byte & 128)` loop of `decodeInteger` (HPACKDecodeBuffer.cpp:124-149). -/
def decodeLoop : List UInt8 → UInt64 → UInt64 → UInt32 → Except DecodeError (UInt64 × List UInt8)
  | [], _, _, _ => .error .bufferUnderflow
  | byte :: bs, integer, f, fexp =>
    if fexp > 64 then .error .integerOverflow
    else if (byte &&& 127).toUInt64 > u64max / f then .error .integerOverflow
    else if u64max - integer ≤ (byte &&& 127).toUInt64 * f then .error .integerOverflow
    else if byte &&& 128 ≠ 0 then
      decodeLoop bs (integer + (byte &&& 127).toUInt64 * f) (f <<< 7) (fexp + 7)
    else .ok (integer + (byte &&& 127).toUInt64 * f, bs)

/-- `HPACKDecodeBuffer::decodeInteger(nbit, integer)` (HPACKDecodeBuffer.cpp:108-123). -/
def decodeInteger (nbit : Nat) : List UInt8 → Except DecodeError (UInt64 × List UInt8)
  | [] => .error .bufferUnderflow
  | b :: bs =>
    if b &&& nbitMask nbit ≠ nbitMask nbit then .ok ((b &&& nbitMask nbit).toUInt64, bs)
    else decodeLoop bs (b &&& nbitMask nbit).toUInt64 1 0

end Model

/-- Proxygen's integer limits: values up to `2^64 - 2` and at most ten continuation octets. -/
def proxygenIntLimit : Spec.IntLimit := ⟨2 ^ 64 - 2, 11⟩

private theorem testBit_mask (n i : Nat) : (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => rw [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit]; rfl
  | succ n ih =>
    have hp := Nat.two_pow_pos n
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.pow_succ]
      have : (2 ^ n * 2 - 1) % 2 = 1 := by omega
      rw [this]; rfl
    | succ i =>
      rw [Nat.testBit_succ, Nat.pow_succ]
      have : (2 ^ n * 2 - 1) / 2 = 2 ^ n - 1 := by omega
      rw [this, ih]
      exact decide_eq_decide.mpr (Nat.succ_lt_succ_iff).symm

theorem and127 (b : UInt8) : (b &&& 127).toNat = b.toNat % 128 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

theorem and128 (b : UInt8) : (b &&& 128 ≠ 0) ↔ 128 ≤ b.toNat := by
  have key : ∀ n, n < 256 → (n &&& 128 ≠ 0 ↔ 128 ≤ n) := by decide +kernel
  have h := key b.toNat b.toNat_lt
  rw [← h, Ne, Ne, ← UInt8.toNat_inj, UInt8.toNat_and]
  rfl

theorem maskNat (b : UInt8) (n : Nat) (hn : n ≤ 8) :
    (b &&& Model.nbitMask n).toNat = b.toNat % 2 ^ n ∧ (Model.nbitMask n).toNat = 2 ^ n - 1 := by
  have hp : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hn
  have hpos := Nat.two_pow_pos n
  have hm : (Model.nbitMask n).toNat = 2 ^ n - 1 := by
    rw [Model.nbitMask, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt8.toNat_and, hm]
  exact ⟨Nat.and_two_pow_sub_one_eq_mod b.toNat n, rfl⟩

private theorem u64max_toNat : Model.u64max.toNat = 2 ^ 64 - 1 := rfl

private theorem shift7 (f : UInt64) (m : Nat) (hf : f.toNat = 2 ^ m) (hm : m + 7 ≤ 63) :
    (f <<< 7).toNat = 2 ^ (m + 7) := by
  have h : 2 ^ m * 2 ^ 7 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show m ≤ 56 by omega)
    have : (2 : Nat) ^ 7 = 128 := rfl
    omega
  rw [UInt64.toNat_shiftLeft, hf, Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mod_eq_of_lt h

private theorem fexp7 (e : UInt32) (he : e.toNat ≤ 63) : (e + 7).toNat = e.toNat + 7 := by
  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)

private theorem gt64 (e : UInt32) : (¬ e > 64) ↔ e.toNat ≤ 64 := by
  simp only [GT.gt, UInt32.lt_iff_toNat_lt, Nat.not_lt]; rfl

private theorem tail_length :
    ∀ (bs : List UInt8) (i m w : Nat) (rest : List UInt8),
      Spec.decodeIntTail bs i m = some (w, rest) → rest.length < bs.length ∧ i ≤ w
  | [], _, _, _, _, h => by simp [Spec.decodeIntTail] at h
  | b :: bs, i, m, w, rest, h => by
    unfold Spec.decodeIntTail at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · have := tail_length bs _ _ w rest h
      exact ⟨by simp only [List.length_cons]; omega, by omega⟩

private theorem loop_length :
    ∀ (bs : List UInt8) (i f : UInt64) (e : UInt32) (v : UInt64) (rest : List UInt8),
      Model.decodeLoop bs i f e = .ok (v, rest) → rest <:+ bs ∧ rest.length < bs.length
  | [], _, _, _, _, _, h => by simp [Model.decodeLoop] at h
  | b :: bs, i, f, e, v, rest, h => by
    unfold Model.decodeLoop at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h
    · have := loop_length bs _ _ _ v rest h
      exact ⟨this.1.trans (List.suffix_cons b bs), by simp; omega⟩
    · cases h; exact ⟨List.suffix_cons b bs, by simp⟩

/-- The guarded `uint64_t` step computes `i + p * 2^m` exactly, below `2^64 - 1`. -/
private theorem step_facts (b : UInt8) (i f : UInt64) (m : Nat) (hf : f.toNat = 2 ^ m)
    (hdiv : ¬ (b &&& 127).toUInt64 > Model.u64max / f)
    (hsum : ¬ Model.u64max - i ≤ (b &&& 127).toUInt64 * f) :
    (i + (b &&& 127).toUInt64 * f).toNat = i.toNat + b.toNat % 128 * 2 ^ m ∧
    i.toNat + b.toNat % 128 * 2 ^ m < 2 ^ 64 - 1 := by
  have hpos := Nat.two_pow_pos m
  have hi := i.toNat_lt
  have hp : ((b &&& 127).toUInt64).toNat = b.toNat % 128 := by rw [UInt8.toNat_toUInt64, and127]
  have hd : (Model.u64max / f).toNat = (2 ^ 64 - 1) / 2 ^ m := by rw [UInt64.toNat_div, hf]; rfl
  rw [GT.gt, UInt64.lt_iff_toNat_lt, hd, hp, Nat.not_lt] at hdiv
  have hmul : b.toNat % 128 * 2 ^ m ≤ 2 ^ 64 - 1 := (Nat.le_div_iff_mul_le hpos).mp hdiv
  have hprod : ((b &&& 127).toUInt64 * f).toNat = b.toNat % 128 * 2 ^ m := by
    rw [UInt64.toNat_mul, hp, hf]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (Model.u64max - i).toNat = 2 ^ 64 - 1 - i.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [u64max_toNat]; omega)),
      u64max_toNat]
  rw [UInt64.le_iff_toNat_le, hsub, hprod, Nat.not_le] at hsum
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_add, hprod]; exact Nat.mod_eq_of_lt (by omega)

private theorem loop_sound :
    ∀ (bs : List UInt8) (i f : UInt64) (e : UInt32) (v : UInt64) (rest : List UInt8),
      e.toNat % 7 = 0 → (e.toNat ≤ 63 → f.toNat = 2 ^ e.toNat) →
      Model.decodeLoop bs i f e = .ok (v, rest) →
      Spec.decodeIntTail bs i.toNat e.toNat = some (v.toNat, rest) ∧ v.toNat < 2 ^ 64 - 1 ∧
      e.toNat + 7 * (bs.length - rest.length) ≤ 70
  | [], _, _, _, _, _, _, _, h => by simp [Model.decodeLoop] at h
  | b :: bs, i, f, e, v, rest, h7, hf, h => by
    unfold Model.decodeLoop at h
    split at h; · cases h
    rename_i hgt
    have he : e.toNat ≤ 63 := by have := (gt64 e).mp hgt; omega
    split at h; · cases h
    rename_i hdiv
    split at h; · cases h
    rename_i hsum
    obtain ⟨hval, hlt⟩ := step_facts b i f e.toNat (hf he) hdiv hsum
    split at h
    · rename_i hc
      have hb := (and128 b).mp hc
      have he7 := fexp7 e he
      have hf7 : (e + 7).toNat ≤ 63 → (f <<< 7).toNat = 2 ^ (e + 7).toNat := by
        intro h63; rw [he7] at h63 ⊢; exact shift7 f _ (hf he) h63
      obtain ⟨h1, h2, h3⟩ := loop_sound bs _ _ _ v rest (by omega) hf7 h
      have hlen := (loop_length bs _ _ _ v rest h).2
      refine ⟨?_, h2, ?_⟩
      · unfold Spec.decodeIntTail
        rw [ite_eq_right (by omega), ← hval, ← he7]; exact h1
      · simp only [List.length_cons]; omega
    · rename_i hc
      have hb : b.toNat < 128 := by
        have := mt (and128 b).mpr hc; omega
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, by omega, by simp; omega⟩
      unfold Spec.decodeIntTail; rw [ite_eq_left hb, hval]

private theorem loop_complete :
    ∀ (bs : List UInt8) (i f : UInt64) (e : UInt32) (w : Nat) (rest : List UInt8),
      e.toNat % 7 = 0 → (e.toNat ≤ 63 → f.toNat = 2 ^ e.toNat) →
      Spec.decodeIntTail bs i.toNat e.toNat = some (w, rest) → w < 2 ^ 64 - 1 →
      e.toNat + 7 * (bs.length - rest.length) ≤ 70 →
      Model.decodeLoop bs i f e = .ok (UInt64.ofNat w, rest)
  | [], _, _, _, _, _, _, _, h, _, _ => by simp [Spec.decodeIntTail] at h
  | b :: bs, i, f, e, w, rest, h7, hf, h, hw, hoct => by
    have ⟨hlen, _⟩ := tail_length _ _ _ _ _ h
    simp only [List.length_cons] at hlen hoct
    have he : e.toNat ≤ 63 := by omega
    have hpos := Nat.two_pow_pos e.toNat
    have hi := i.toNat_lt
    have hstep : i.toNat + b.toNat % 128 * 2 ^ e.toNat ≤ w := by
      unfold Spec.decodeIntTail at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · exact (tail_length _ _ _ _ _ h).2
    have hp : ((b &&& 127).toUInt64).toNat = b.toNat % 128 := by rw [UInt8.toNat_toUInt64, and127]
    have hgt : ¬ e > 64 := (gt64 e).mpr (by omega)
    have hdiv : ¬ (b &&& 127).toUInt64 > Model.u64max / f := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt64.toNat_div, hf he, hp, u64max_toNat, Nat.not_lt]
      exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hsum : ¬ Model.u64max - i ≤ (b &&& 127).toUInt64 * f := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_mul, hp, hf he,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [u64max_toNat]; omega)),
        u64max_toNat, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨hval, _⟩ := step_facts b i f e.toNat (hf he) hdiv hsum
    unfold Model.decodeLoop
    rw [ite_eq_right hgt, ite_eq_right hdiv, ite_eq_right hsum]
    unfold Spec.decodeIntTail at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_right (fun hc => by have := (and128 b).mp hc; omega)]
      have hof : i + (b &&& 127).toUInt64 * f =
          UInt64.ofNat (i.toNat + b.toNat % 128 * 2 ^ e.toNat) := by
        apply UInt64.toNat_inj.mp; rw [hval, UInt64.toNat_ofNat']
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hof]
    · rename_i hb
      rw [ite_eq_left ((and128 b).mpr (by omega))]
      have he7 := fexp7 e he
      have hrest := (tail_length _ _ _ _ _ h).1
      apply loop_complete bs _ _ _ w rest (by omega) _ (by rw [hval, he7]; exact h) hw
        (by rw [he7]; omega)
      intro h63; rw [he7] at h63 ⊢; exact shift7 f _ (hf he) h63

/-- Soundness: every value Proxygen decodes is the §5.1 value of the same octets within
Proxygen's limits, and decoding resumes exactly where §5.1 stops. -/
theorem decodeInteger_sound (n : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (bs : List UInt8) (v : UInt64)
    (rest : List UInt8) (h : Model.decodeInteger n bs = .ok (v, rest)) :
    Spec.decodeIntLimited proxygenIntLimit n bs = some (v.toNat, rest) := by
  have h2 : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn.1; simpa using this
  have h256 : 2 ^ n ≤ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn.2; simpa using this
  cases bs with
  | nil => simp [Model.decodeInteger] at h
  | cons b bs =>
    simp only [Model.decodeInteger] at h
    obtain ⟨hm, hmask⟩ := maskNat b n hn.2
    have hlt := Nat.mod_lt b.toNat (Nat.two_pow_pos n)
    by_cases hne : b &&& Model.nbitMask n ≠ Model.nbitMask n
    · rw [ite_eq_left hne] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hne' : b.toNat % 2 ^ n ≠ 2 ^ n - 1 := by
        intro heq; apply hne; apply UInt8.toNat_inj.mp; rw [hm, hmask, heq]
      have hp : b.toNat % 2 ^ n < 2 ^ n - 1 := by omega
      simp only [Spec.decodeIntLimited, Spec.decodeInt, UInt8.toNat_toUInt64, hm, ite_eq_left hp,
        proxygenIntLimit]
      exact ite_eq_left ⟨by omega, by simp⟩
    · rw [ite_eq_right hne] at h
      have heq' : b.toNat % 2 ^ n = 2 ^ n - 1 := by
        have := congrArg UInt8.toNat (Decidable.not_not.mp hne); rw [hm, hmask] at this; exact this
      obtain ⟨h1, -, h3⟩ := loop_sound bs _ 1 0 v rest (by simp) (by simp) h
      have hp : ¬ b.toNat % 2 ^ n < 2 ^ n - 1 := by omega
      simp only [UInt8.toNat_toUInt64, hm, heq', UInt32.toNat_zero] at h1 h3
      simp only [Spec.decodeIntLimited, Spec.decodeInt, ite_eq_right hp, h1, proxygenIntLimit]
      simp only [List.length_cons] at h3 ⊢
      have := (loop_length bs _ _ _ v rest h).2
      have h2' := (loop_sound bs _ 1 0 v rest (by simp) (by simp) h).2.1
      exact ite_eq_left ⟨by omega, by omega⟩

/-- Completeness: every §5.1 encoding within Proxygen's limits decodes to the same value. -/
theorem decodeInteger_complete (n : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (bs : List UInt8) (w : Nat)
    (rest : List UInt8) (h : Spec.decodeIntLimited proxygenIntLimit n bs = some (w, rest)) :
    Model.decodeInteger n bs = .ok (UInt64.ofNat w, rest) := by
  have h2 : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn.1; simpa using this
  have h256 : 2 ^ n ≤ 256 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn.2; simpa using this
  unfold Spec.decodeIntLimited at h
  cases hdec : Spec.decodeInt n bs with
  | none => rw [hdec] at h; cases h
  | some p =>
    obtain ⟨v, r⟩ := p
    rw [hdec] at h
    dsimp only at h
    by_cases hlim : v ≤ proxygenIntLimit.maxValue ∧ bs.length - r.length ≤ proxygenIntLimit.maxOctets
    · rw [ite_eq_left hlim] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [proxygenIntLimit] at hlim
      cases bs with
      | nil => simp [Spec.decodeInt] at hdec
      | cons b bs =>
        obtain ⟨hm, hmask⟩ := maskNat b n hn.2
        have hlt := Nat.mod_lt b.toNat (Nat.two_pow_pos n)
        simp only [Spec.decodeInt] at hdec
        simp only [Model.decodeInteger]
        by_cases hp : b.toNat % 2 ^ n < 2 ^ n - 1
        · rw [ite_eq_left hp] at hdec
          simp only [Option.some.injEq, Prod.mk.injEq] at hdec
          obtain ⟨rfl, rfl⟩ := hdec
          rw [ite_eq_left (fun heq => by have := congrArg UInt8.toNat heq; rw [hm, hmask] at this; omega)]
          have hof : (b &&& Model.nbitMask n).toUInt64 = UInt64.ofNat (b.toNat % 2 ^ n) := by
            apply UInt64.toNat_inj.mp
            rw [UInt8.toNat_toUInt64, hm, UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [hof]
        · rw [ite_eq_right hp] at hdec
          rw [ite_eq_right (fun hne => hne (UInt8.toNat_inj.mp (by rw [hm, hmask]; omega)))]
          have hi : ((b &&& Model.nbitMask n).toUInt64).toNat = 2 ^ n - 1 := by
            rw [UInt8.toNat_toUInt64, hm]; omega
          have hrest := (tail_length _ _ _ _ _ hdec).1
          apply loop_complete bs _ 1 0 _ _ (by simp) (by simp) (by rw [hi]; simpa using hdec)
            (by omega)
          simp only [List.length_cons] at hlim; simp; omega
    · rw [ite_eq_right hlim] at h; cases h

/-- Decoding never reads past the buffer: what remains is a proper suffix of the input. -/
theorem decodeInteger_suffix (n : Nat) (bs : List UInt8) (v : UInt64) (rest : List UInt8)
    (h : Model.decodeInteger n bs = .ok (v, rest)) : rest <:+ bs ∧ rest.length < bs.length := by
  cases bs with
  | nil => simp [Model.decodeInteger] at h
  | cons b bs =>
    simp only [Model.decodeInteger] at h
    by_cases hne : b &&& Model.nbitMask n ≠ Model.nbitMask n
    · rw [ite_eq_left hne] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨List.suffix_cons b bs, by simp⟩
    · rw [ite_eq_right hne] at h
      have := loop_length bs _ _ _ v rest h
      exact ⟨this.1.trans (List.suffix_cons b bs), by simp; omega⟩

/-- The decoded integer is zero exactly when its prefix bits are, and then only the prefix
octet is consumed. -/
theorem decodeIntLimited_prefix (lim : Spec.IntLimit) (n : Nat) (hn : 1 ≤ n) (b : UInt8)
    (tl : List UInt8) (i : Nat) (r : List UInt8)
    (h : Spec.decodeIntLimited lim n (b :: tl) = some (i, r)) :
    (b.toNat % 2 ^ n = 0 ↔ i = 0) ∧ (i = 0 → r = tl) := by
  have h2 : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hn; simpa using this
  unfold Spec.decodeIntLimited at h
  cases hd : Spec.decodeInt n (b :: tl) with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨v, r'⟩ := p
    rw [hd] at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Spec.decodeInt] at hd
      split at hd
      · simp only [Option.some.injEq, Prod.mk.injEq] at hd; obtain ⟨rfl, rfl⟩ := hd
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · have := (tail_length _ _ _ _ _ hd).2
        exact ⟨⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩,
          fun h0 => absurd h0 (by omega)⟩
    · cases h

theorem decodeIntLimited_le (lim : Spec.IntLimit) (n : Nat) (bs : List UInt8) (v : Nat)
    (rest : List UInt8) (h : Spec.decodeIntLimited lim n bs = some (v, rest)) : v ≤ lim.maxValue := by
  unfold Spec.decodeIntLimited at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; omega
    · cases h
  · cases h

/-- §5.1 decoding consumes at least the prefix octet. -/
theorem decodeIntLimited_length (lim : Spec.IntLimit) (n : Nat) (bs : List UInt8) (v : Nat)
    (rest : List UInt8) (h : Spec.decodeIntLimited lim n bs = some (v, rest)) :
    rest.length < bs.length := by
  unfold Spec.decodeIntLimited at h
  cases bs with
  | nil => simp [Spec.decodeInt] at h
  | cons b bs =>
    cases hd : Spec.decodeInt n (b :: bs) with
    | none => rw [hd] at h; cases h
    | some p =>
      obtain ⟨v', r⟩ := p
      rw [hd] at h; dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [Spec.decodeInt] at hd
        split at hd
        · simp only [Option.some.injEq, Prod.mk.injEq] at hd; obtain ⟨-, rfl⟩ := hd; simp
        · have := (tail_length _ _ _ _ _ hd).1; simp; omega
      · cases h

end ProxygenH2
