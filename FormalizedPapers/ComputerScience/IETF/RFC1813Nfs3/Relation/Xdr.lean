/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Xdr
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Xdr

/-!
# EdenFS XDR against RFC 4506

* The encoders emit the RFC encodings (`serializeFixed_eq`, `serializeVariable_eq`). These
  equalities of total byte functions hold for every input; they are RFC encodings on the
  inputs the slice's call sites produce (lengths below 2^32).
* `serializedSize` of a fixed-length byte array is `N` while its encoding takes
  `roundUp N` bytes: they agree exactly when `N` is a multiple of 4
  (`serializedSizeFixedArray_eq_iff`). The only instantiation, `createverf3`, has `N = 8`.
* Every decoder accepts every RFC encoding with the same value and remainder
  (`deserializeFixedArray_of_decFixed`, `deserializeBytes_of_decVar`,
  `deserializeBool_of_decBool`, `deserializeUIntVector_of_decUIntArray`), and accepts
  more: unread padding, any nonzero boolean, and lengths above a declared maximum.
* The `IOBuf` decoder, which skips `checkLength`, accepts exactly what the byte-vector
  decoder accepts (`deserializeIOBuf_eq`).
-/

namespace EdenNfs.Relation

open EdenNfs.Spec EdenNfs.Model

theorem roundUp_eq (n : Nat) : Model.roundUp n = EdenNfs.roundUp n := by
  unfold Model.roundUp EdenNfs.roundUp pad; omega

theorem roundUp_sub (n : Nat) : Model.roundUp n - n = pad n := by
  rw [roundUp_eq]; unfold EdenNfs.roundUp; omega

theorem serializeFixed_eq (d : Bytes) : serializeFixed d = encFixed d := by
  simp [serializeFixed, encFixed, addPadding, zeros, roundUp_sub]

theorem serializeVariable_eq (d : Bytes) : serializeVariable d = encVar d := by
  simp [serializeVariable, encVar, serializeFixed_eq]

theorem serializeBool_eq (b : Bool) : serializeBool b = encBool b := rfl

/-- The size accounting of `std::array<uint8_t, N>` matches its encoding exactly when
`N` is a multiple of 4. -/
theorem serializedSizeFixedArray_eq_iff (d : Bytes) :
    serializedSizeFixedArray d.length = (serializeFixed d).length ↔ d.length % 4 = 0 := by
  rw [serializeFixed_eq, encFixed_length]
  unfold serializedSizeFixedArray EdenNfs.roundUp pad
  constructor
  · intro h; omega
  · intro h; omega

/-- For `N` not a multiple of 4 the accounting is short by `pad N` bytes. -/
theorem serializedSizeFixedArray_short (d : Bytes) :
    serializedSizeFixedArray d.length + pad d.length = (serializeFixed d).length := by
  rw [serializeFixed_eq, encFixed_length]; rfl

theorem serializedSizeBytes_eq (d : Bytes) :
    serializedSizeBytes d = (serializeVariable d).length := by
  rw [serializeVariable_eq, encVar_length, serializedSizeBytes, roundUp_eq]

theorem skipPadding_append {len : Nat} {p : Bytes} (hp : p.length = pad len) (r : Bytes) :
    skipPadding len (p ++ r) = some r := by
  simp [skipPadding, skip, roundUp_sub, ← hp]

/-- The fixed-array decoder accepts `N` bytes followed by any `pad N` bytes. -/
theorem deserializeFixedArray_append (d p r : Bytes) (hp : p.length = pad d.length) :
    deserializeFixedArray d.length (d ++ p ++ r) = some (d, r) := by
  simp [deserializeFixedArray, List.append_assoc, split?_append, skipPadding_append hp]

theorem deserializeFixedArray_of_decFixed {n : Nat} {bs d r : Bytes}
    (h : decFixed n bs = some (d, r)) : deserializeFixedArray n bs = some (d, r) := by
  obtain ⟨rfl, rfl⟩ := decFixed_eq_some h
  simp only [encFixed]
  exact deserializeFixedArray_append d _ r (by simp [zeros])

/-- The byte-vector and string decoder accepts a length, that many bytes and any
`pad len` bytes. -/
theorem deserializeBytes_append (d p r : Bytes) (h32 : d.length < 2 ^ 32)
    (hp : p.length = pad d.length) :
    deserializeBytes (be32 d.length ++ d ++ p ++ r) = some (d, r) := by
  simp [deserializeBytes, List.append_assoc, rd32_be32 h32, checkLength, split?_append,
    skipPadding_append hp]

theorem deserializeBytes_of_decVar {m : Nat} {bs d r : Bytes}
    (h : decVar m bs = some (d, r)) : deserializeBytes bs = some (d, r) := by
  have h32 : d.length < 2 ^ 32 := by
    unfold decVar at h; split at h
    · rename_i n r1 h1; split at h
      · obtain ⟨-, rfl⟩ := decFixed_eq_some h; exact rd32_lt h1
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  obtain ⟨rfl, -⟩ := decVar_eq_some h
  simp only [encVar, encFixed, ← List.append_assoc]
  exact deserializeBytes_append d _ r h32 (by simp [zeros])

/-- A length above the declared maximum `m` is accepted: RFC 5531 `opaque_auth` bodies
(`m = 400`) and MOUNT paths (`m = 1024`) go through this decoder. -/
theorem deserializeBytes_over_max {m : Nat} (d r : Bytes) (h32 : d.length < 2 ^ 32)
    (hm : m < d.length) :
    decVar m (encVar d ++ r) = none ∧ deserializeBytes (encVar d ++ r) = some (d, r) := by
  constructor
  · simp [decVar, encVar, List.append_assoc, rd32_be32 h32, Nat.not_le.mpr hm]
  · simp only [encVar, encFixed, ← List.append_assoc]
    exact deserializeBytes_append d _ r h32 (by simp [zeros])

theorem deserializeIOBuf_eq : deserializeIOBuf = deserializeBytes := by
  funext bs
  unfold deserializeIOBuf deserializeBytes
  split
  · rename_i len r _
    by_cases hc : checkLength len r = true
    · simp [hc]
    · have : r.length < len := by simp [checkLength] at hc; omega
      simp [hc, split?_none.mpr this]
  · rfl

theorem deserializeBool_of_decBool {bs r : Bytes} {b : Bool} (h : decBool bs = some (b, r)) :
    deserializeBool bs = some (b, r) := by
  rw [decBool_eq_some h]
  cases b <;> simp [deserializeBool, encBool, rd32_be32]

theorem deserializeUInts_eq (n : Nat) : deserializeUInts n = decUInts n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext bs
    unfold deserializeUInts decUInts
    rw [ih]
    rcases rd32 bs with _ | ⟨v, r⟩
    · rfl
    · dsimp only
      rcases decUInts k r with _ | ⟨vs, r'⟩ <;> rfl

theorem decUInts_length {n : Nat} {bs r : Bytes} {xs : List Nat}
    (h : decUInts n bs = some (xs, r)) : 4 * n ≤ bs.length := by
  induction n generalizing bs xs r with
  | zero => simp
  | succ k ih =>
    unfold decUInts at h
    split at h
    · rename_i v r1 h1
      split at h
      · rename_i vs' r2 h2
        have := ih h2
        rw [rd32_eq_some h1]; simp [be32_length]; omega
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem deserializeUIntVector_of_decUIntArray {m : Nat} {bs r : Bytes} {xs : List Nat}
    (h : decUIntArray m bs = some (xs, r)) : deserializeUIntVector bs = some (xs, r) := by
  unfold decUIntArray at h
  unfold deserializeUIntVector
  split at h
  · rename_i n r1 h1
    split at h
    · have := decUInts_length h
      have hn : n ≤ r1.length / 4 := by omega
      simp [h1, hn, deserializeUInts_eq, h]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end EdenNfs.Relation
