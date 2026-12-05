/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8949Cbor.Spec
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Arith

/-!
# Heads: network byte order and the shortest head

`readHead_encodeHead`, `shortest_headInfo` and `encodeHead_unique` make `encodeHead` the one
shortest head of §4.1/§4.2.1 for the argument-bearing major types 0 to 6, and every one of them is
restricted to those major types: `readHead_encodeHead` reads back the head of any `mt < 7` and
`n < 2 ^ 64`; `shortest_headInfo` says that, for `mt < 7`, that head satisfies `Head.shortest`;
and `encodeHead_unique` says that a head `readHead` returned, whose additional information is not
31 and which satisfies `Head.shortest`, is `encodeHead` of its major type and argument.
`Head.shortest` is false for major type 7, so `encodeHead_unique` does not apply to it either.
Major type 7 is outside these claims: `encodeHead 7 24` is `f8 18`, a head `readHead` reads but
`wf` rejects, since a simple value below 32 has no two-byte form (§3.3), and the shortest float
encoding of §4.2.1 depends on the value, not the magnitude of its bits (the parameter `floatOk` of
`Cbor.det`): `fa 3f 80 00 00` (binary32 1.0) reads as a head with a four-byte argument above
65535, yet its preferred serialization is the binary16 `f9 3c 00`. `Head.shortest` on a hand-built
head is only the arithmetic condition, not a claim that the head was read: `shortest_headInfo`
holds for every `n`, while `readHead_encodeHead` returns that head only for `n < 2 ^ 64`.
-/

namespace Cbor

/-- `Stun.be` of no octets, for `simp`. -/
@[simp] private theorem be_nil : Stun.be [] = 0 := rfl

@[simp] theorem beBytes_length (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

theorem beNat_beBytes (k n : Nat) : Stun.be (beBytes k n) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [beBytes, Nat.mod_one]
  | succ k ih =>
    rw [beBytes, Stun.be_cons, ih, beBytes_length, UInt8.toNat_ofNat',
      show (2 : Nat) ^ 8 = 256 from rfl, Nat.pow_succ,
      Quic.Arith.mod_mul n (256 ^ k) 256, Nat.add_comm, Nat.mul_comm]

theorem beBytes_mod (k n : Nat) : beBytes k (n % 256 ^ k) = beBytes k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [beBytes]
    congr 1
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat', Nat.reducePow]
      rw [Nat.pow_succ, Quic.Arith.mod_mul_div _ _ _ (Nat.pow_pos (by decide)), Nat.mod_mod]
    · rw [← ih n, ← ih (n % 256 ^ (k + 1)), Nat.pow_succ, Nat.mod_mul_right_mod]

theorem beBytes_beNat (xs : Bytes) : beBytes xs.length (Stun.be xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hlt := Stun.be_lt xs
    simp only [List.length_cons, beBytes]
    congr 1
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', Stun.be_cons, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 256))]
      rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
      simp [Nat.mod_eq_of_lt hb]
    · rw [← beBytes_mod, Stun.be_cons, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt, ih]


/-- The additional information `encodeHead` uses for the argument `n`. -/
def headInfo (n : Nat) : Nat :=
  if n < 24 then n else if n < 256 then 24 else if n < 65536 then 25
  else if n < 4294967296 then 26 else 27

theorem toNat_ofNat_lt {m : Nat} (h : m < 256) : (UInt8.ofNat m).toNat = m := by
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- §4.1, major types 0 to 6: reading the preferred head of an argument below `2 ^ 64` gives back
the head and the rest of the input. -/
theorem readHead_encodeHead {mt n : Nat} (hmt : mt < 7) (hn : n < 2 ^ 64) (t : Bytes) :
    readHead (encodeHead mt n ++ t) = some (⟨mt, headInfo n, n⟩, t) := by
  unfold encodeHead headInfo
  by_cases h1 : n < 24
  · have hb := toNat_ofNat_lt (m := mt * 32 + n) (by omega)
    have e1 : (mt * 32 + n) % 32 = n := by omega
    have e2 : (mt * 32 + n) / 32 = mt := by omega
    simp [h1, readHead, readHeadBody, e1, show (mt * 32 + n) % 256 = mt * 32 + n by omega, e2]
  by_cases h2 : n < 256
  · have hb := toNat_ofNat_lt (m := mt * 32 + 24) (by omega)
    have e1 : (mt * 32 + 24) % 32 = 24 := by omega
    have e2 : (mt * 32 + 24) / 32 = mt := by omega
    have hn' := toNat_ofNat_lt h2
    simp [h1, h2, readHead, readHeadBody, e1, e2, EdenNfs.split?, Stun.be_cons, hn',
      show (mt * 32 + 24) % 256 = mt * 32 + 24 by omega]
  by_cases h3 : n < 65536
  · have hb := toNat_ofNat_lt (m := mt * 32 + 25) (by omega)
    have e1 : (mt * 32 + 25) % 32 = 25 := by omega
    have e2 : (mt * 32 + 25) / 32 = mt := by omega
    simp only [h1, h2, h3, ↓reduceIte, List.cons_append, readHead, readHeadBody, hb, e1, e2]
    rw [EdenNfs.split?_append_of (beBytes_length 2 n)]
    simp [beNat_beBytes, Nat.mod_eq_of_lt h3]
  by_cases h4 : n < 4294967296
  · have hb := toNat_ofNat_lt (m := mt * 32 + 26) (by omega)
    have e1 : (mt * 32 + 26) % 32 = 26 := by omega
    have e2 : (mt * 32 + 26) / 32 = mt := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, readHead, readHeadBody, hb, e1, e2]
    rw [EdenNfs.split?_append_of (beBytes_length 4 n)]
    simp [beNat_beBytes, Nat.mod_eq_of_lt h4]
  · have hb := toNat_ofNat_lt (m := mt * 32 + 27) (by omega)
    have e1 : (mt * 32 + 27) % 32 = 27 := by omega
    have e2 : (mt * 32 + 27) / 32 = mt := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, readHead, readHeadBody, hb, e1, e2]
    rw [EdenNfs.split?_append_of (beBytes_length 8 n)]
    simp [beNat_beBytes, Nat.mod_eq_of_lt hn]

/-- §4.1/§4.2.1, major types 0 to 6: the head that `encodeHead` writes for `n`, with additional
information `headInfo n`, meets the shortest-argument rule. -/
theorem shortest_headInfo {mt : Nat} (hmt : mt < 7) (n : Nat) :
    (Head.mk mt (headInfo n) n).shortest = true := by
  unfold headInfo Head.shortest
  by_cases h1 : n < 24 <;> by_cases h2 : n < 256 <;> by_cases h3 : n < 65536 <;>
    by_cases h4 : n < 4294967296 <;> simp [hmt, h1, h2, h3, h4] <;> omega

theorem ofNat_toNat_split (ib : UInt8) : UInt8.ofNat (ib.toNat / 32 * 32 + ib.toNat % 32) = ib := by
  rw [show ib.toNat / 32 * 32 + ib.toNat % 32 = ib.toNat by omega]
  exact UInt8.ofNat_toNat

/-- §4.2.1, major types 0 to 6 (`Head.shortest` is false for major type 7): a head that is as
short as possible is `encodeHead` of its argument. -/
theorem encodeHead_unique {bs t : Bytes} {h : Head} (hr : readHead bs = some (h, t))
    (h31 : h.ai ≠ 31) (hs : h.shortest = true) : bs = encodeHead h.mt h.arg ++ t := by
  match bs with
  | [] => simp [readHead] at hr
  | ib :: rest =>
    have hib := ofNat_toNat_split ib
    have hlt := UInt8.toNat_lt ib
    unfold readHead readHeadBody at hr
    by_cases a1 : ib.toNat % 32 < 24
    · simp only [a1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp [encodeHead, a1, hib]
    by_cases a2 : ib.toNat % 32 < 28
    · simp only [a1, a2, ↓reduceIte] at hr
      split at hr
      · next a r hta =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [EdenNfs.split?] at hta
        split at hta
        · next hle =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hta
          obtain ⟨ha, hr⟩ := hta
          have hlen : a.length = 2 ^ (ib.toNat % 32 - 24) := by
            rw [← ha, List.length_take]; omega
          have hrest : rest = a ++ r := by rw [← ha, ← hr, List.take_append_drop]
          have hbe := Stun.be_lt a
          have hbb := beBytes_beNat a
          rw [hlen] at hbe hbb
          subst hrest
          simp only [Head.shortest] at hs
          have : ib.toNat % 32 = 24 ∨ ib.toNat % 32 = 25 ∨ ib.toNat % 32 = 26 ∨
              ib.toNat % 32 = 27 := by omega
          rcases this with e | e | e | e <;> simp only [e] at hs hbe hbb hlen ⊢ <;>
            simp only [Nat.reducePow, Nat.reduceSub] at hbe hbb hlen <;> simp at hs
          · have hn1 : ¬ Stun.be a < 24 := by omega
            have hn2 : Stun.be a < 256 := hbe
            simp only [encodeHead, hn1, hn2, ↓reduceIte]
            have hib' : UInt8.ofNat (ib.toNat / 32 * 32 + 24) = ib := by rw [← e]; exact hib
            rw [hib']
            conv => lhs; rw [← hbb]
            simp [beBytes]
          · have hn1 : ¬ Stun.be a < 24 := by omega
            have hn2 : ¬ Stun.be a < 256 := by omega
            have hn3 : Stun.be a < 65536 := hbe
            simp only [encodeHead, hn1, hn2, hn3, ↓reduceIte]
            have hib' : UInt8.ofNat (ib.toNat / 32 * 32 + 25) = ib := by rw [← e]; exact hib
            rw [hib', hbb]; rfl
          · have hn1 : ¬ Stun.be a < 24 := by omega
            have hn2 : ¬ Stun.be a < 256 := by omega
            have hn3 : ¬ Stun.be a < 65536 := by omega
            have hn4 : Stun.be a < 4294967296 := hbe
            simp only [encodeHead, hn1, hn2, hn3, hn4, ↓reduceIte]
            have hib' : UInt8.ofNat (ib.toNat / 32 * 32 + 26) = ib := by rw [← e]; exact hib
            rw [hib', hbb]; rfl
          · have hn1 : ¬ Stun.be a < 24 := by omega
            have hn2 : ¬ Stun.be a < 256 := by omega
            have hn3 : ¬ Stun.be a < 65536 := by omega
            have hn4 : ¬ Stun.be a < 4294967296 := by omega
            simp only [encodeHead, hn1, hn2, hn3, hn4, ↓reduceIte]
            have hib' : UInt8.ofNat (ib.toNat / 32 * 32 + 27) = ib := by rw [← e]; exact hib
            rw [hib', hbb]; rfl
        · simp at hta
      · simp at hr
    by_cases a3 : ib.toNat % 32 = 31
    · simp only [a3, ↓reduceIte] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp at h31
    · simp [a1, a2, a3] at hr

end Cbor
