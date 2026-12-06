/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Aessiv

/-!
# Relation: facebook/time AES-SIV structure vs RFC 4493 and RFC 5297

For every block cipher `E` (any function on 16-octet blocks): `mulByX` is `dbl`, so
the subkeys `newCMAC` derives are RFC 4493 §2.3's (its key-length checks are not modeled);
`compute` is RFC 4493 §2.4 CMAC over `E` (AES-CMAC when `E` is AES-128);
`xorEndAndCompute` returns `.ok` (CMAC of `data xorend last`); `s2v` with the cached `d0`
returns `.ok` (RFC 5297 §2.4 S2V); the CTR counter is §2.6's `Q`.
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

/-! ## `mulByX` is `dbl` -/

theorem shl_or_zero : ∀ b : UInt8, ((b <<< 1) ||| 0).toNat = 2 * b.toNat % 256 :=
  forall_uint8 (by decide +kernel)

theorem shl_or_one : ∀ b : UInt8, ((b <<< 1) ||| 1).toNat = 2 * b.toNat % 256 + 1 :=
  forall_uint8 (by decide +kernel)

theorem shr_seven : ∀ c : UInt8, c >>> 7 = if c.toNat < 128 then 0 else 1 :=
  forall_uint8 (by decide +kernel)

theorem shl_xor_zero : ∀ b : UInt8, ((b <<< 1) ^^^ 0).toNat = 2 * b.toNat % 256 :=
  forall_uint8 (by decide +kernel)

theorem byte_shift (b c : UInt8) :
    ((b <<< 1) ||| (c >>> 7)).toNat = 2 * b.toNat % 256 + c.toNat / 128 := by
  rw [shr_seven c]
  have := c.toNat_lt
  by_cases h : c.toNat < 128
  · rw [ite_eq_left h, shl_or_zero]; omega
  · rw [ite_eq_right h, shl_or_one]; omega

theorem length_shiftLoop (l : List UInt8) (r : UInt8) : (shiftLoop l r).length = l.length := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => rfl
    | cons c rest' => simp only [shiftLoop, List.length_cons] at ih ⊢; rw [ih]

/-- Doubling as integers: twice the value is the shifted-out bit at `256^n` plus the
shifted string. -/
theorem shiftLoop_carry : ∀ (l : List UInt8), l ≠ [] →
    2 * beNat l = (l.headD 0).toNat / 128 * 256 ^ l.length + beNat (shiftLoop l 0) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons b rest ih =>
    intro _
    cases rest with
    | nil =>
      simp only [shiftLoop, beNat, List.length_nil, List.length_cons, Nat.pow_zero,
        Nat.mul_one, Nat.add_zero, List.headD_cons, Nat.zero_add, Nat.pow_one]
      rw [shl_xor_zero]; have := b.toNat_lt; omega
    | cons c rest' =>
      have ih' := ih (by simp)
      have e1 : shiftLoop (b :: c :: rest') 0 =
          ((b <<< 1) ||| (c >>> 7)) :: shiftLoop (c :: rest') 0 := rfl
      have e2 : beNat (b :: c :: rest') =
          b.toNat * 256 ^ (c :: rest').length + beNat (c :: rest') := rfl
      have e3 : beNat (((b <<< 1) ||| (c >>> 7)) :: shiftLoop (c :: rest') 0) =
          ((b <<< 1) ||| (c >>> 7)).toNat * 256 ^ (c :: rest').length +
            beNat (shiftLoop (c :: rest') 0) := by
        show _ * 256 ^ (shiftLoop (c :: rest') 0).length + _ = _
        rw [length_shiftLoop]
      have hlen : (b :: c :: rest').length = (c :: rest').length + 1 := rfl
      rw [e1, e3, e2, byte_shift, hlen, Nat.pow_succ]
      simp only [List.headD_cons] at ih' ⊢
      have hb := b.toNat_lt
      generalize 256 ^ (c :: rest').length = M at *
      generalize beNat (c :: rest') = X at *
      generalize beNat (shiftLoop (c :: rest') 0) = Y at *
      generalize b.toNat = B at *
      generalize c.toNat = C at *
      have hbyte : 2 * B = B / 128 * 256 + 2 * B % 256 := by omega
      have key : 2 * (B * M) = B / 128 * (M * 256) + 2 * B % 256 * M := by
        calc 2 * (B * M) = (2 * B) * M := (Nat.mul_assoc _ _ _).symm
          _ = (B / 128 * 256 + 2 * B % 256) * M := by rw [← hbyte]
          _ = B / 128 * (M * 256) + 2 * B % 256 * M := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 M]
      rw [Nat.mul_add, key, Nat.add_mul, ih']
      omega

theorem shiftLoop_zero (l : List UInt8) (hl : l.length = 16) :
    shiftLoop l 0 = shl1 l := by
  apply beNat_inj
  · rw [length_shiftLoop, hl, shl1, length_beBytes]
  · have hne : l ≠ [] := fun h => by rw [h] at hl; cases hl
    have hc := shiftLoop_carry l hne
    have hlt := beNat_lt (shiftLoop l 0)
    rw [length_shiftLoop, hl] at hlt
    rw [hl] at hc
    rw [shl1, beNat_beBytes, hc, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlt]

theorem xor_zero_byte (x : UInt8) : x ^^^ 0 = x := UInt8.xor_zero

theorem shiftLoop_reduce : ∀ (l : List UInt8) (r : UInt8), l ≠ [] →
    shiftLoop l r = xorB (shiftLoop l 0) (zeros (l.length - 1) ++ [r]) := by
  intro l r
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons b rest ih =>
    intro _
    cases rest with
    | nil =>
      simp only [shiftLoop, xorB, zeros, List.length_cons, List.length_nil, Nat.sub_self,
        List.replicate_zero, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left]
      congr 1
      rw [xor_zero_byte]
    | cons c rest' =>
      have := ih (by simp)
      simp only [shiftLoop, List.length_cons, Nat.add_sub_cancel] at this ⊢
      rw [this]
      simp only [xorB, zeros, List.replicate_succ, List.cons_append, List.zipWith_cons_cons]
      rw [xor_zero_byte]

theorem msb_iff : ∀ b : UInt8, (decide (128 ≤ b.toNat) = true) ↔ (b >>> 7).toNat = 1 :=
  forall_uint8 (by decide +kernel)

/-- `mulByX` is RFC 5297 §2.3 `dbl` on every block. -/
theorem mulByX_eq_dbl (s : List UInt8) (hs : s.length = 16) : mulByX s = dbl s := by
  have hne : s ≠ [] := fun h => by rw [h] at hs; cases hs
  unfold mulByX dbl msb
  by_cases hm : decide (128 ≤ (s.headD 0).toNat) = true
  · rw [ite_eq_left ((msb_iff _).mp hm), ite_eq_left hm, shiftLoop_reduce s _ hne, shiftLoop_zero s hs,
      hs]
    rfl
  · have hm' : ¬ (s.headD 0 >>> 7).toNat = 1 := fun h => hm ((msb_iff _).mpr h)
    rw [ite_eq_right hm', ite_eq_right hm, shiftLoop_zero s hs]

theorem length_dbl (s : List UInt8) : (dbl s).length = 16 := by
  unfold dbl shl1 rb
  split
  · simp [length_xorB, length_beBytes, zeros]
  · exact length_beBytes 16 _

/-- `newCMAC`'s subkeys are RFC 4493 §2.3's. -/
theorem newCMACKeys_eq (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16) :
    newCMACKeys E = subkeys E := by
  unfold newCMACKeys subkeys
  rw [mulByX_eq_dbl _ (hE _), mulByX_eq_dbl _ (length_dbl _)]

/-! ## `compute` is AES-CMAC -/

theorem xorB_comm (a b : List UInt8) : xorB a b = xorB b a := by
  unfold xorB
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp only [List.zipWith_cons_cons]; rw [UInt8.xor_comm, ih]

theorem computeLoop_eq (E : List UInt8 → List UInt8) : ∀ (k : Nat) (x m : List UInt8),
    computeLoop E k x m = (cbc E x (blocks k m), m.drop (16 * k)) := by
  intro k
  induction k with
  | zero => intro x m; rfl
  | succ k ih =>
    intro x m
    simp only [computeLoop, blocks, cbc, ih]
    rw [xorB_comm, List.drop_drop]
    congr 2
    omega

theorem nb_eq (L : Nat) :
    (if 0 < L ∧ L % 16 = 0 then L / 16 - 1 else L / 16) =
      (if L = 0 then 1 else (L + 15) / 16) - 1 := by
  by_cases h0 : L = 0
  · subst h0; rfl
  · rw [ite_eq_right h0]
    by_cases hm : L % 16 = 0
    · rw [ite_eq_left ⟨by omega, hm⟩]; omega
    · rw [ite_eq_right (fun h => hm h.2)]; omega

/-- `compute` is RFC 4493 §2.4 CMAC over `E` (AES-CMAC when `E` is AES-128), for every
block cipher and message. -/
theorem compute_eq_cmac (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16)
    (m : List UInt8) : compute E (newCMACKeys E).1 (newCMACKeys E).2 m = cmac E m := by
  rw [newCMACKeys_eq E hE]
  unfold compute cmac
  simp only
  rw [nb_eq, computeLoop_eq]
  simp only
  rw [xorB_comm]
  congr 2
  unfold lastBlock padding padByte
  have hiff : (m.drop (16 * ((if m.length = 0 then 1 else (m.length + 15) / 16) - 1))).length =
      16 ↔ (m.length ≠ 0 ∧ m.length % 16 = 0) := by
    rw [List.length_drop]
    by_cases h0 : m.length = 0
    · rw [ite_eq_left h0, h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h.1⟩
    · rw [ite_eq_right h0]
      by_cases hm : m.length % 16 = 0
      · exact ⟨fun _ => ⟨h0, hm⟩, fun _ => by omega⟩
      · exact ⟨fun h => absurd h (by omega), fun h => absurd h.2 hm⟩
  by_cases hf : m.length ≠ 0 ∧ m.length % 16 = 0
  · rw [ite_eq_left (hiff.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (fun h => hf (hiff.mp h)), ite_eq_right hf]

/-! ## The CTR counter -/

/-- `ctrCrypt`'s counter is RFC 5297 §2.6 `Q = V bitand (1^64 0 1^31 0 1^31)`. -/
theorem ctrCounter_eq (v : List UInt8) (hv : v.length = 16) : ctrCounter v = ctrQ v := by
  match v, hv with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    simp only [ctrCounter, ctrQ, ctrMask, List.set, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, List.zipWith_cons_cons, List.zipWith_nil_left]
    have h : ∀ x : UInt8, x &&& 0xFF = x := forall_uint8 (by decide +kernel)
    simp only [h]

/-! ## `xorEndAndCompute` is CMAC of `data xorend last` -/

theorem xorB_take (a b : List UInt8) (k : Nat) :
    (xorB a b).take k = xorB (a.take k) (b.take k) := List.take_zipWith

theorem xorB_drop (a b : List UInt8) (k : Nat) :
    (xorB a b).drop k = xorB (a.drop k) (b.drop k) := List.drop_zipWith

theorem xorB_assoc (a b c : List UInt8) : xorB (xorB a b) c = xorB a (xorB b c) := by
  unfold xorB
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs => simp only [List.zipWith_cons_cons]; rw [UInt8.xor_assoc, ih]

/-- Folding `c` into the chaining value's last octets is folding it into the block. -/
theorem fold_xor (a o c : List UInt8) (q : Nat) (ha : a.length = 16) (ho : o.length = 16)
    (hq : q ≤ 16) :
    (xorB a o).take q ++ xorB ((xorB a o).drop q) c =
      xorB o (a.take q ++ xorB (a.drop q) c) := by
  rw [xorB_take, xorB_drop]
  conv => rhs; rw [← List.take_append_drop q o]
  unfold xorB
  rw [List.zipWith_append (by simp; omega)]
  congr 1
  · exact xorB_comm _ _
  · show xorB (xorB (a.drop q) (o.drop q)) c = xorB (o.drop q) (xorB (a.drop q) c)
    rw [xorB_comm (a.drop q) (o.drop q), xorB_assoc]

/-- Before the fold `last` is the whole block and at least a block of `data` remains;
after it `last` and `data` have the same length, below one block. -/
def Phase (data last : List UInt8) : Prop :=
  (last.length = 16 ∧ 16 ≤ data.length) ∨ (last.length = data.length ∧ data.length < 16)

theorem xorend_drop16 (data last : List UInt8) (hl : last.length = 16)
    (hd : 32 ≤ data.length) :
    xorend (data.drop 16) last = (xorend data last).drop 16 := by
  unfold xorend
  rw [List.drop_append_of_le_length (by simp; omega), List.length_drop, hl, List.drop_drop,
    List.drop_take, show 16 + (data.length - 16 - 16) = data.length - 16 by omega]

theorem xorend_take16 (data last : List UInt8) (hl : last.length = 16)
    (hd : 32 ≤ data.length) : (xorend data last).take 16 = data.take 16 := by
  unfold xorend
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, hl,
    Nat.min_eq_left (by omega)]

theorem fold_block (data last : List UInt8) (q : Nat) (hl : last.length = 16)
    (hq : data.length = q + 16) (hq16 : q ≤ 16) :
    (xorend data last).take 16 =
      (data.take 16).take q ++ xorB ((data.take 16).drop q) (last.take (16 - q)) := by
  unfold xorend
  rw [hl, hq, Nat.add_sub_cancel, List.take_append, List.take_take, List.take_take,
    List.length_take, Nat.min_eq_left (by omega : q ≤ data.length), Nat.min_eq_left hq16,
    Nat.min_eq_right hq16, List.drop_take, xorB_take]

theorem fold_rest (data last : List UInt8) (q : Nat) (hl : last.length = 16)
    (hq : data.length = q + 16) (hq16 : q ≤ 16) :
    (xorend data last).drop 16 = xorB (data.drop 16) (last.drop (16 - q)) := by
  unfold xorend
  rw [hl, hq, Nat.add_sub_cancel, List.drop_append, List.length_take,
    Nat.min_eq_left (by omega : q ≤ data.length), List.drop_eq_nil_of_le (by simp; omega),
    List.nil_append, xorB_drop, List.drop_drop, show q + (16 - q) = 16 by omega]

theorem xorend_eq_xorB {a b : List UInt8} (h : a.length = b.length) :
    xorend a b = xorB a b := by
  unfold xorend; rw [h, Nat.sub_self]; rfl

theorem xorEndLoop_eq (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16) :
    ∀ (k i sp : Nat) (out data last : List UInt8), out.length = 16 → Phase data last →
      sp + 16 = 16 * i + data.length → 16 * k < data.length →
      (xorEndLoop E k i sp out data last).1 = cbc E out (blocks k (xorend data last)) ∧
      xorend (xorEndLoop E k i sp out data last).2.1 (xorEndLoop E k i sp out data last).2.2 =
        (xorend data last).drop (16 * k) ∧
      Phase (xorEndLoop E k i sp out data last).2.1 (xorEndLoop E k i sp out data last).2.2 ∧
      (xorEndLoop E k i sp out data last).2.1.length = data.length - 16 * k := by
  intro k
  induction k with
  | zero =>
    intro i sp out data last _ hp _ _
    exact ⟨rfl, by simp [xorEndLoop], hp, by simp [xorEndLoop]⟩
  | succ k ih =>
    intro i sp out data last ho hp hsp hk
    have hl : last.length = 16 := by
      rcases hp with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · omega
    by_cases hfold : sp < (i + 1) * 16
    · have hk0 : k = 0 := by omega
      subst hk0
      have hq16 : data.length - 16 ≤ 16 := by omega
      have hp' : (i + 1) * 16 - sp = 16 - (data.length - 16) := by omega
      simp only [xorEndLoop, ite_eq_left hfold, hp']
      have hq : data.length = (data.length - 16) + 16 := by omega
      generalize hqd : data.length - 16 = q at hq hq16
      have hfx := fold_xor (data.take 16) out (last.take (16 - q)) (16 - (16 - q))
        (by simp; omega) ho (by omega)
      rw [show 16 - (16 - q) = q by omega] at hfx
      have hd16 : (data.drop 16).length = q := by simp; omega
      have hl16 : (last.drop (16 - q)).length = q := by simp; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 16 - (16 - q) = q by omega, hfx, ← fold_block data last q hl hq hq16]
        rfl
      · rw [xorend_eq_xorB (by rw [hd16, hl16]), Nat.mul_one, fold_rest data last q hl hq hq16]
      · exact Or.inr ⟨by rw [hd16, hl16], by rw [hd16]; omega⟩
      · rw [List.length_drop]; exact hqd
    · have h32 : 32 ≤ data.length := by omega
      simp only [xorEndLoop, ite_eq_right hfold]
      have hp1 : Phase (data.drop 16) last := Or.inl ⟨hl, by simp; omega⟩
      obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) sp (E (xorB (data.take 16) out)) (data.drop 16) last
        (hE _) hp1 (by simp; omega) (by simp; omega)
      rw [xorend_drop16 data last hl h32] at r1 r2
      refine ⟨?_, ?_, r3, ?_⟩
      · rw [r1, xorB_comm, ← xorend_take16 data last hl h32]
        rfl
      · rw [r2, List.drop_drop, show 16 + 16 * k = 16 * (k + 1) by omega]
      · rw [r4, List.length_drop]; omega

/-- `xorEndAndCompute` is the CMAC over `E` of `data xorend last` (RFC 5297 §2.1, §2.4). -/
theorem xorEndAndCompute_eq (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16)
    (data last : List UInt8) (hl : last.length = 16) (hd : 16 ≤ data.length) :
    xorEndAndCompute E (newCMACKeys E).1 (newCMACKeys E).2 data last =
      .ok (cmac E (xorend data last)) := by
  have hD : (xorend data last).length = data.length := by
    unfold xorend; simp [length_xorB, hl]; omega
  have hn0 : ¬ data.length = 0 := by omega
  have hnb : (if data.length % 16 = 0 then data.length / 16 - 1 else data.length / 16) =
      (data.length + 15) / 16 - 1 := by
    by_cases hm : data.length % 16 = 0
    · rw [ite_eq_left hm]; omega
    · rw [ite_eq_right hm]; omega
  have hk : 16 * ((data.length + 15) / 16 - 1) < data.length := by omega
  obtain ⟨r1, r2, r3, r4⟩ := xorEndLoop_eq E hE ((data.length + 15) / 16 - 1)
    0 (data.length - 16) zero16 data last (by rfl) (Or.inl ⟨hl, hd⟩) (by omega) hk
  rw [newCMACKeys_eq E hE]
  unfold xorEndAndCompute cmac
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only
  rw [hnb, hD, ite_eq_right hn0]
  generalize xorEndLoop E ((data.length + 15) / 16 - 1) 0 (data.length - 16) zero16 data last
    = res at r1 r2 r3 r4
  obtain ⟨out, rest, last'⟩ := res
  simp only at r1 r2 r3 r4 ⊢
  have heq : rest.length = last'.length := by
    rcases r3 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [h1]; omega
    · exact h1.symm
  rw [xorend_eq_xorB heq] at r2
  rw [r2, r1, xorB_comm]
  have hflag : rest.length = 16 ↔ (data.length ≠ 0 ∧ data.length % 16 = 0) := by
    rw [r4]
    by_cases hm : data.length % 16 = 0
    · exact ⟨fun _ => ⟨hn0, hm⟩, fun _ => by omega⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h.2 hm⟩
  have hlb : (List.drop (16 * ((data.length + 15) / 16 - 1)) (xorend data last)).length =
      rest.length := by rw [← r2, length_xorB, heq, Nat.min_self]
  unfold padding padByte
  by_cases hf : data.length ≠ 0 ∧ data.length % 16 = 0
  · rw [ite_eq_left (hflag.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (fun h => hf (hflag.mp h)), ite_eq_right hf, hlb]

/-! ## `s2v` is S2V -/

theorem xorB_zeros (l : List UInt8) : xorB l (zeros l.length) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (x ^^^ 0) :: xorB xs (zeros xs.length) = x :: xs
    rw [xor_zero_byte, ih]

theorem xorB_take_left (a b : List UInt8) : xorB a b = xorB (a.take b.length) b := by
  unfold xorB
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp only [List.zipWith_cons_cons, List.length_cons, List.take_succ_cons]; rw [ih]

theorem getD_append_length (l₁ : List UInt8) (x : UInt8) (rest : List UInt8) :
    (l₁ ++ x :: rest).getD l₁.length 0 = x := by
  induction l₁ with
  | nil => rfl
  | cons y ys ih => exact ih

theorem drop_append_length_succ (l₁ : List UInt8) (x : UInt8) (rest : List UInt8) :
    (l₁ ++ x :: rest).drop (l₁.length + 1) = rest := by
  induction l₁ with
  | nil => rfl
  | cons y ys ih => exact ih

/-- The short-string branch of `s2v` writes `dbl(D) xor pad(Sn)`. -/
theorem pad_block (D msg : List UInt8) (hD : D.length = 16) (hm : msg.length < 16) :
    (xorB D msg ++ D.drop msg.length).take msg.length ++
        [((xorB D msg ++ D.drop msg.length).getD msg.length 0) ^^^ padByte] ++
        (xorB D msg ++ D.drop msg.length).drop (msg.length + 1) =
      xorB D (padding msg) := by
  have hlen : (xorB D msg).length = msg.length := by rw [length_xorB, hD]; omega
  obtain ⟨x, rest, hx⟩ : ∃ x rest, D.drop msg.length = x :: rest := by
    cases h : D.drop msg.length with
    | nil => exfalso; have := congrArg List.length h; simp at this; omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hrest : rest.length = 15 - msg.length := by
    have := congrArg List.length hx; simp at this; omega
  rw [hx]
  conv => lhs; rw [← hlen]
  rw [List.take_left, getD_append_length, drop_append_length_succ]
  have hp : padding msg = msg ++ (padByte :: zeros (15 - msg.length)) := by
    simp [padding, padByte]
  have hDs : D = D.take msg.length ++ x :: rest := by rw [← hx, List.take_append_drop]
  rw [hp, hDs]
  have htl : (D.take msg.length).length = msg.length := by simp; omega
  unfold xorB
  rw [List.zipWith_append htl, List.zipWith_cons_cons]
  rw [show List.zipWith (· ^^^ ·) (D.take msg.length ++ x :: rest) msg =
      xorB (D.take msg.length) msg from by
    rw [show List.zipWith (· ^^^ ·) (D.take msg.length ++ x :: rest) msg =
      xorB (D.take msg.length ++ x :: rest) msg from rfl, xorB_take_left, List.take_left' htl]]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  congr 2
  rw [← hrest]
  exact (xorB_zeros rest).symm

theorem length_cmac (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16)
    (m : List UInt8) : (cmac E m).length = 16 := hE _

theorem s2v_fold (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16) :
    ∀ (cs : List (List UInt8)) (b : List UInt8), b.length = 16 →
      cs.foldl (fun b c => xorB (mulByX b) (compute E (newCMACKeys E).1 (newCMACKeys E).2 c)) b =
        cs.foldl (fun d s => xorB (dbl d) (cmac E s)) b ∧
      (cs.foldl (fun d s => xorB (dbl d) (cmac E s)) b).length = 16 := by
  intro cs
  induction cs with
  | nil => intro b hb; exact ⟨rfl, hb⟩
  | cons c cs ih =>
    intro b hb
    have hn : (xorB (dbl b) (cmac E c)).length = 16 := by
      rw [length_xorB, length_dbl, length_cmac E hE]; rfl
    simp only [List.foldl_cons]
    rw [mulByX_eq_dbl b hb, compute_eq_cmac E hE]
    exact ih _ hn

/-- `s2v` with `NewAESSIV`'s cached `d0` is RFC 5297 §2.4 S2V over the components then
the message, for every block cipher. -/
theorem s2v_eq (E : List UInt8 → List UInt8) (hE : ∀ x, (E x).length = 16)
    (msg : List UInt8) (cs : List (List UInt8)) :
    Go.s2v E (newCMACKeys E).1 (newCMACKeys E).2 msg cs = .ok (Spec.s2v E cs msg) := by
  unfold Go.s2v Spec.s2v
  have h0 := length_cmac E hE zero16
  obtain ⟨hf, hl⟩ := s2v_fold E hE cs (compute E (newCMACKeys E).1 (newCMACKeys E).2 zero16)
    (by rw [compute_eq_cmac E hE]; exact h0)
  simp only
  rw [hf, compute_eq_cmac E hE]
  rw [compute_eq_cmac E hE] at hl
  by_cases hm : 16 ≤ msg.length
  · rw [ite_eq_left hm, ite_eq_left hm, xorEndAndCompute_eq E hE msg _ hl hm]
  · rw [ite_eq_right hm, ite_eq_right hm, mulByX_eq_dbl _ hl, compute_eq_cmac E hE,
      pad_block _ msg (length_dbl _) (by omega)]

end Ntp.Relation
