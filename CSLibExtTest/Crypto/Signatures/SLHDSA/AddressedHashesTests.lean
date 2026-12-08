/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.SLHDSA.AddressedHashes

/-!
# SLH-DSA address and hash-call tests

The hex strings below come from the field layouts of FIPS 205 Figs. 3–9 and 18;
the compressed examples use the largest layer byte and a tree index with its high bit set.
The hash and expansion stand-ins return a marked ramp only on an exact expected input.
This checks the bytes passed to each primitive, not any cryptographic property.
-/

namespace Cslib.Crypto.Signatures.SLHDSA

example : [AddressType.wotsHash.code, AddressType.wotsPK.code, AddressType.tree.code,
    AddressType.forsTree.code, AddressType.forsRoots.code, AddressType.wotsPRF.code,
    AddressType.forsPRF.code] = [0, 1, 2, 3, 4, 5, 6] := by
  simp only [AddressType.code_eq]

example :
    [Address.encode (.wotsHash 0x01020304 0x0a0b0c0d0e0f101112131415 0x21222324 0x31323334 0x41424344),
     Address.encode (.wotsPK 0x01020304 0x0a0b0c0d0e0f101112131415 0x21222324),
     Address.encode (.tree 0x01020304 0x0a0b0c0d0e0f101112131415 0x31323334 0x41424344),
     Address.encode (.forsTree 0x0a0b0c0d0e0f101112131415 0x21222324 0x31323334 0x41424344),
     Address.encode (.forsRoots 0x0a0b0c0d0e0f101112131415 0x21222324),
     Address.encode (.wotsPRF 0x01020304 0x0a0b0c0d0e0f101112131415 0x21222324 0x31323334),
     Address.encode (.forsPRF 0x0a0b0c0d0e0f101112131415 0x21222324 0x41424344)] =
    [0x010203040a0b0c0d0e0f10111213141500000000212223243132333441424344,
     0x010203040a0b0c0d0e0f10111213141500000001212223240000000000000000,
     0x010203040a0b0c0d0e0f10111213141500000002000000003132333441424344,
     0x000000000a0b0c0d0e0f10111213141500000003212223243132333441424344,
     0x000000000a0b0c0d0e0f10111213141500000004212223240000000000000000,
     0x010203040a0b0c0d0e0f10111213141500000005212223243132333400000000,
     0x000000000a0b0c0d0e0f10111213141500000006212223240000000041424344] := by
  simp only [Address.encode_eq, Address.fields_eq, AddressType.code_eq]
  decide

example :
    [Address.encodeCompressed (.wotsHash 0xff 0xfedcba9876543210 0x21222324 0x31323334 0x41424344),
     Address.encodeCompressed (.wotsPK 0xff 0xfedcba9876543210 0x21222324),
     Address.encodeCompressed (.tree 0xff 0xfedcba9876543210 0x31323334 0x41424344),
     Address.encodeCompressed (.forsTree 0xfedcba9876543210 0x21222324 0x31323334 0x41424344),
     Address.encodeCompressed (.forsRoots 0xfedcba9876543210 0x21222324),
     Address.encodeCompressed (.wotsPRF 0xff 0xfedcba9876543210 0x21222324 0x31323334),
     Address.encodeCompressed (.forsPRF 0xfedcba9876543210 0x21222324 0x41424344)] =
    [0xfffedcba987654321000212223243132333441424344,
     0xfffedcba987654321001212223240000000000000000,
     0xfffedcba987654321002000000003132333441424344,
     0x00fedcba987654321003212223243132333441424344,
     0x00fedcba987654321004212223240000000000000000,
     0xfffedcba987654321005212223243132333400000000,
     0x00fedcba987654321006212223240000000041424344] := by
  simp only [Address.encodeCompressed_eq, Address.fields_eq, AddressType.code_eq]
  decide

example : Address.encode (.wotsHash 0 0 0 0 0) ≠ Address.encode (.wotsHash 0 0 0 0 1) := by
  simp only [Address.encode_eq, Address.fields_eq, AddressType.code_eq]
  decide

example (a : Address 32 96) (h : a.encode = Address.encode (.wotsPK 1 2 3)) :
    a = .wotsPK 1 2 3 := Address.encode_injective h

example : bytesBE (n := 2) 0x0100 = [1, 0] := by rw [bytesBE_eq]; decide
example : bytesBE (n := 0) 0 = [] := by rw [bytesBE_eq]; decide

private def ramp (d : Nat) (marker : UInt8) : List UInt8 :=
  (List.range d).map fun i => marker + UInt8.ofNat i

private def marked (cases : List (List UInt8 × UInt8)) (input : List UInt8) (out : Nat) :
    Vector UInt8 out :=
  match cases.find? (fun c => c.1 == input) with
  | some (_, marker) => Vector.ofFn fun i => marker + UInt8.ofNat i.val
  | none => Vector.replicate out 0

private def full : Address 32 96 := .wotsPRF 1 0x0203 0x04050607 0x08090a0b
private def compressed : Address 8 64 := .wotsPRF 1 0x0203 0x04050607 0x08090a0b

-- The FIPS address fields are literal bytes here, with the leading zero bytes of each field.
private def adrs : List UInt8 :=
  [0, 0, 0, 1] ++ List.replicate 10 0 ++ [2, 3] ++
    [0, 0, 0, 5, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0]

private def adrsc : List UInt8 :=
  [1, 0, 0, 0, 0, 0, 0, 2, 3, 5, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0]

private def shakeChecks : Prop :=
  let framed := [0x11, 0x22] ++ adrs
  let calls := AddressedHashes.shake (n := 2) (m := 3) (marked
    [(framed ++ [0x31, 0x32], 10), (framed ++ [0x41, 0x42, 0x43, 0x44], 20), (framed, 30),
     (framed ++ [0x51, 0x52], 40), ([0x61, 0x62, 0x71, 0x72, 0x81], 50),
     ([0x71, 0x72, 0x11, 0x22, 0x91, 0x92], 60)])
  (calls.f #v[0x11, 0x22] full #v[0x31, 0x32]).toList = [10, 11] ∧
  (calls.h #v[0x11, 0x22] full #v[0x41, 0x42, 0x43, 0x44]).toList = [20, 21] ∧
  (calls.t 0 #v[0x11, 0x22] full #v[]).toList = [30, 31] ∧
  (calls.prf #v[0x11, 0x22] #v[0x51, 0x52] full).toList = [40, 41] ∧
  (calls.prfMsg #v[0x61, 0x62] #v[0x71, 0x72] [0x81]).toList = [50, 51] ∧
  (calls.hMsg #v[0x71, 0x72] #v[0x11, 0x22] #v[0x91, 0x92] []).toList = [60, 61, 62]

example : shakeChecks := by
  simp only [shakeChecks, AddressedHashes.shake_eq, full, Address.encode_eq, Address.fields_eq,
    AddressType.code_eq, bytesBE_eq]
  decide

-- The concrete SHA-2 frames contain up to 246 bytes before list and vector reduction.
section

set_option maxRecDepth 4096

private def sha2SmallChecks : Prop :=
  let seed := Vector.replicate 16 0x11
  let rand := Vector.replicate 16 0x22
  let root := Vector.replicate 16 0x33
  let key := Vector.replicate 16 0x44
  let framed := List.replicate 16 0x11 ++ List.replicate 48 0 ++ adrsc
  let sha256 := fun x => marked
    [(framed ++ List.replicate 16 0x51, 10), (framed ++ List.replicate 32 0x52, 30),
     (framed ++ List.replicate 48 0x53, 50), (framed ++ List.replicate 16 0x44, 70),
     (List.replicate 16 0x22 ++ List.replicate 16 0x11 ++ List.replicate 16 0x33 ++ [0xab], 90)] x 32
  let hmac256 := fun (k : Vector UInt8 16) x =>
    marked [(List.replicate 16 0x44 ++ List.replicate 16 0x22 ++ [0xab], 120)] (k.toList ++ x) 32
  let mgf1 := marked [(List.replicate 16 0x22 ++ List.replicate 16 0x11 ++ ramp 32 90, 150)]
  let calls := AddressedHashes.sha2_128 (m := 30) sha256 hmac256 mgf1
  (calls.f seed compressed (Vector.replicate 16 0x51)).toList = ramp 16 10 ∧
  (calls.h seed compressed (Vector.replicate 32 0x52)).toList = ramp 16 30 ∧
  (calls.t 3 seed compressed (Vector.replicate 48 0x53)).toList = ramp 16 50 ∧
  (calls.prf seed key compressed).toList = ramp 16 70 ∧
  (calls.prfMsg key rand [0xab]).toList = ramp 16 120 ∧
  (calls.hMsg rand seed root [0xab]).toList = ramp 30 150

example : sha2SmallChecks := by
  simp only [sha2SmallChecks, AddressedHashes.sha2_128_eq, compressed, Address.encodeCompressed_eq,
    Address.fields_eq, AddressType.code_eq, bytesBE_eq]
  decide

private def sha2WideChecks (n m pad256 pad512 : Nat) (hn : n = 24 ∨ n = 32) : Prop :=
  let seed := Vector.replicate n 0x11
  let rand := Vector.replicate n 0x22
  let root := Vector.replicate n 0x33
  let key := Vector.replicate n 0x44
  let prefix256 := List.replicate n 0x11 ++ List.replicate pad256 0 ++ adrsc
  let prefix512 := List.replicate n 0x11 ++ List.replicate pad512 0 ++ adrsc
  let sha256 := fun x => marked
    [(prefix256 ++ List.replicate n 0x51, 10), (prefix256 ++ List.replicate n 0x44, 30)] x 32
  let sha512 := fun x => marked
    [(prefix512 ++ List.replicate (2 * n) 0x52, 50), (prefix512 ++ List.replicate (3 * n) 0x53, 70),
     (List.replicate n 0x22 ++ List.replicate n 0x11 ++ List.replicate n 0x33, 90)] x 64
  let hmac512 := fun (k : Vector UInt8 n) x =>
    marked [(List.replicate n 0x44 ++ List.replicate n 0x22 ++ [0xcd], 120)] (k.toList ++ x) 64
  let mgf1 := marked [(List.replicate n 0x22 ++ List.replicate n 0x11 ++ ramp 64 90, 150)]
  let calls := AddressedHashes.sha2_192_256 (m := m) hn sha256 sha512 hmac512 mgf1
  (calls.f seed compressed (Vector.replicate n 0x51)).toList = ramp n 10 ∧
  (calls.prf seed key compressed).toList = ramp n 30 ∧
  (calls.h seed compressed (Vector.replicate (2 * n) 0x52)).toList = ramp n 50 ∧
  (calls.t 3 seed compressed (Vector.replicate (3 * n) 0x53)).toList = ramp n 70 ∧
  (calls.prfMsg key rand [0xcd]).toList = ramp n 120 ∧
  (calls.hMsg rand seed root []).toList = ramp m 150

example : sha2WideChecks 24 39 40 104 (Or.inl rfl) := by
  simp only [sha2WideChecks, AddressedHashes.sha2_192_256_eq, compressed, Address.encodeCompressed_eq,
    Address.fields_eq, AddressType.code_eq, bytesBE_eq]
  decide

example : sha2WideChecks 32 47 32 96 (Or.inr rfl) := by
  simp only [sha2WideChecks, AddressedHashes.sha2_192_256_eq, compressed, Address.encodeCompressed_eq,
    Address.fields_eq, AddressType.code_eq, bytesBE_eq]
  decide

end

end Cslib.Crypto.Signatures.SLHDSA
