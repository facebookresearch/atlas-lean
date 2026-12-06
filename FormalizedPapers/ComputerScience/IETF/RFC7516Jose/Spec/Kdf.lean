/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Bytes

/-!
# Concat KDF for ECDH-ES (RFC 7518 §4.6.2; NIST SP 800-56A §5.8.1)

`K(i) = H(counter_i ‖ Z ‖ OtherInfo)` for `i = 1 … reps`, `reps = ⌈keydatalen / hashlen⌉`, and
the key is the leftmost `keydatalen` bits. For Direct Key Agreement, `OtherInfo` is
`AlgorithmID ‖ PartyUInfo ‖ PartyVInfo ‖ SuppPubInfo` with `SuppPrivInfo` empty; the first three
are `Datalen ‖ Data` with a 32-bit big-endian `Datalen`, and `SuppPubInfo` is `keydatalen`
(bits) as a 32-bit big-endian integer. The digest `H` (SHA-256, 32 octets) is a parameter.
-/

namespace Jose.Kdf

/-- A 32-bit big-endian integer: the low 32 bits of `n`. -/
def be32 (n : Nat) : List UInt8 :=
  [.ofNat (n / 16777216), .ofNat (n / 65536), .ofNat (n / 256), .ofNat n]

/-- `Datalen ‖ Data`. -/
def lenPrefixed (d : List UInt8) : List UInt8 := be32 d.length ++ d

/-- `OtherInfo` for Direct Key Agreement: `Data` of `AlgorithmID` is the `enc` value. -/
def otherInfo (algId apu apv : List UInt8) (keydatalen : Nat) : List UInt8 :=
  lenPrefixed algId ++ lenPrefixed apu ++ lenPrefixed apv ++ be32 keydatalen

/-- Hash input of round `i`. -/
def roundInput (i : Nat) (z oi : List UInt8) : List UInt8 := be32 i ++ z ++ oi

/-- `⌈keydatalen / 256⌉` rounds of SHA-256. -/
def reps (keydatalen : Nat) : Nat := (keydatalen + 255) / 256

/-- The Concat KDF with digest `H`, for `keydatalen` a multiple of 8. -/
def concatKdf (H : List UInt8 → List UInt8) (z oi : List UInt8) (keydatalen : Nat) :
    List UInt8 :=
  ((List.range (reps keydatalen)).flatMap fun i => H (roundInput (i + 1) z oi)).take
    (keydatalen / 8)

/-- For keys of at most 256 bits one round suffices (every `enc` of RFC 7518 §5.3). -/
theorem concatKdf_single (H : List UInt8 → List UInt8) (z oi : List UInt8) {k : Nat}
    (h0 : 0 < k) (h : k ≤ 256) : concatKdf H z oi k = (H (roundInput 1 z oi)).take (k / 8) := by
  have : reps k = 1 := by unfold reps; omega
  simp [concatKdf, this]

theorem be32_length (n : Nat) : (be32 n).length = 4 := rfl

private theorem ofNat_eq {a b : Nat} (h : (UInt8.ofNat a) = UInt8.ofNat b) : a % 256 = b % 256 := by
  have := congrArg UInt8.toNat h
  simpa [UInt8.toNat_ofNat'] using this

/-- `be32` is injective below `2 ^ 32`. -/
theorem be32_inj {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (h : be32 n = be32 m) :
    n = m := by
  simp only [be32, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have := ofNat_eq h1; have := ofNat_eq h2; have := ofNat_eq h3; have := ofNat_eq h4
  omega

/-- `Datalen ‖ Data` is prefix-free below `2 ^ 32` octets: the length field delimits the data. -/
theorem lenPrefixed_append_inj {a b r s : List UInt8} (ha : a.length < 2 ^ 32)
    (hb : b.length < 2 ^ 32) (h : lenPrefixed a ++ r = lenPrefixed b ++ s) : a = b ∧ r = s := by
  unfold lenPrefixed at h
  have t4 : ∀ n, (be32 n).take 4 = be32 n := fun n => List.take_of_length_le (by rw [be32_length]; exact Nat.le_refl 4)
  have d4 : ∀ n, (be32 n).drop 4 = [] := fun n => List.drop_of_length_le (by rw [be32_length]; exact Nat.le_refl 4)
  have h4 : be32 a.length = be32 b.length := by
    have := congrArg (List.take 4) h
    simpa [List.append_assoc, List.take_append, be32_length, t4] using this
  have hl := be32_inj ha hb h4
  have hrest : a ++ r = b ++ s := by
    have := congrArg (List.drop 4) h
    simpa [List.append_assoc, List.drop_append, be32_length, d4] using this
  have hab : a = b := by
    have := congrArg (List.take a.length) hrest
    simpa [List.take_append, hl] using this
  subst hab
  exact ⟨rfl, List.append_cancel_left hrest⟩

/-- Domain separation: with the three payloads below `2 ^ 32` octets and `keydatalen` below
`2 ^ 32` bits, `OtherInfo` determines the `enc` value, both party infos and
`keydatalen`, so distinct parameters give distinct KDF inputs. -/
theorem otherInfo_inj {a u v a' u' v' : List UInt8} {k k' : Nat}
    (ha : a.length < 2 ^ 32) (hu : u.length < 2 ^ 32) (hv : v.length < 2 ^ 32)
    (ha' : a'.length < 2 ^ 32) (hu' : u'.length < 2 ^ 32) (hv' : v'.length < 2 ^ 32)
    (hk : k < 2 ^ 32) (hk' : k' < 2 ^ 32) (h : otherInfo a u v k = otherInfo a' u' v' k') :
    a = a' ∧ u = u' ∧ v = v' ∧ k = k' := by
  unfold otherInfo at h
  simp only [List.append_assoc] at h
  obtain ⟨e1, h1⟩ := lenPrefixed_append_inj ha ha' h
  obtain ⟨e2, h2⟩ := lenPrefixed_append_inj hu hu' h1
  obtain ⟨e3, h3⟩ := lenPrefixed_append_inj hv hv' h2
  exact ⟨e1, e2, e3, be32_inj hk hk' h3⟩

end Jose.Kdf
