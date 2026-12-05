/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Rpc
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Nfs3

/-!
# RFC examples and boundaries for the specification
-/

namespace EdenNfsTest.Spec

open EdenNfs EdenNfs.Spec
open scoped EdenNfs

set_option synthInstance.maxSize 512

/-! ## RFC 4506 -/

/-- ASCII "sillyprog", "lisp", "john", "(quit)" and ".". -/
def sillyprogName : Bytes := [0x73, 0x69, 0x6c, 0x6c, 0x79, 0x70, 0x72, 0x6f, 0x67]
/-- The octets of "lisp". -/
def lisp : Bytes := [0x6c, 0x69, 0x73, 0x70]
/-- The octets of "john". -/
def john : Bytes := [0x6a, 0x6f, 0x68, 0x6e]
/-- The octets of "(quit)". -/
def quit : Bytes := [0x28, 0x71, 0x75, 0x69, 0x74, 0x29]
/-- The octets of ".". -/
def dot : Bytes := [0x2e]

/-- RFC 4506 §7: the "file" of user "john", program "sillyprog", data "(quit)". -/
def sillyprog : Bytes :=
  [0, 0, 0, 9, 0x73, 0x69, 0x6c, 0x6c, 0x79, 0x70, 0x72, 0x6f, 0x67, 0, 0, 0,
   0, 0, 0, 2, 0, 0, 0, 4, 0x6c, 0x69, 0x73, 0x70, 0, 0, 0, 4, 0x6a, 0x6f, 0x68, 0x6e,
   0, 0, 0, 6, 0x28, 0x71, 0x75, 0x69, 0x74, 0x29, 0, 0]

example : encVar sillyprogName ++ encUInt 2 ++ encVar lisp ++ encVar john ++ encVar quit = sillyprog := by
  decide +kernel

example : (Dec.bind (decVar 255) fun name => Dec.bind rd32 fun kind =>
    Dec.bind (decVar 255) fun interp => Dec.bind (decVar 32) fun owner =>
    Dec.bind (decVar 65535) fun data bs => some ((name, kind, interp, owner, data), bs)) sillyprog =
    some ((sillyprogName, 2, lisp, john, quit), []) := by decide +kernel

-- §3: `n + r` is a multiple of 4.
example : [pad 0, pad 1, pad 2, pad 3, pad 4, pad 5] = [0, 3, 2, 1, 0, 3] := by decide +kernel

-- §4.9: residual bytes must be zero; §4.10: a length over the maximum is not an encoding.
example : decFixed 3 [1, 2, 3, 0] = some ([1, 2, 3], []) := by decide +kernel
example : decFixed 3 [1, 2, 3, 7] = none := by decide +kernel
example : decFixed 3 [1, 2, 3] = none := by decide +kernel
example : decVar 2 (encVar [1, 2, 3]) = none := by decide +kernel
example : decVar 3 (encVar [1, 2, 3]) = some ([1, 2, 3], []) := by decide +kernel

-- §4.4: only 0 and 1 are booleans.
example : decBool (be32 1) = some (true, []) ∧ decBool (be32 2) = none := by decide +kernel

-- §4.13: a count over the maximum.
example : decUIntArray 1 (encUIntArray [5, 6]) = none := by decide +kernel
example : decUIntArray 2 (encUIntArray [5, 6]) = some ([5, 6], []) := by decide +kernel

/-! ## RFC 5531 -/

-- §11: two fragments, the first not last, make one record.
example : readRecord (be32 2 ++ [1, 2] ++ be32 (lastBit + 1) ++ [3] ++ [9]) =
    some ([1, 2, 3], [9]) := by decide +kernel

-- A zero-length fragment is allowed; an incomplete record is not read.
example : readRecord (be32 0 ++ be32 (lastBit + 1) ++ [3]) = some ([3], []) := by decide +kernel
example : readRecord (be32 2 ++ [1, 2] ++ be32 (lastBit + 2) ++ [3]) = none := by decide +kernel
example : readRecord (be32 (lastBit + 1)) = none := by decide +kernel

-- §8.2: an `opaque_auth` body of more than 400 bytes is not one.
example : decOpaqueAuth (be32 0 ++ encVar (zeros 401)) = none := by decide +kernel
example : decOpaqueAuth (be32 0 ++ encVar (zeros 400)) = some (⟨0, zeros 400⟩, []) := by decide +kernel
example : decOpaqueAuth (be32 6 ++ encVar []) = some (⟨6, []⟩, []) := by decide +kernel
example : decOpaqueAuth (be32 4 ++ encVar []) = some (⟨4, []⟩, []) := by decide +kernel
example : decOpaqueAuth (be32 390004 ++ encVar []) = some (⟨390004, []⟩, []) := by decide +kernel
example : decOpaqueAuth (be32 7 ++ encVar []) = none := by decide +kernel
example : decOpaqueAuth (be32 200100000 ++ encVar []) = some (⟨200100000, []⟩, []) := by
  decide +kernel
example : decOpaqueAuth (be32 200000000 ++ encVar []) = none := by decide +kernel
example : decOpaqueAuth (be32 4294967295 ++ encVar []) = none := by decide +kernel

-- §9: the reply decision.
/-- NFS version 3 (program 100003) with procedures 0 to 21, every parameter decoding. -/
def nfs : Program := ⟨100003, 3, 3, fun p => if p < 22 then some fun _ => true else none⟩

example : serverReply nfs ⟨1, 3, 100003, 3, 0, ⟨0, []⟩, ⟨0, []⟩⟩ [] = .rpcMismatch 2 2 := by
  decide +kernel
example : serverReply nfs ⟨1, 2, 100003, 2, 0, ⟨0, []⟩, ⟨0, []⟩⟩ [] =
    .accepted (.progMismatch 3 3) := by decide +kernel
example : serverReply nfs ⟨1, 2, 100003, 3, 22, ⟨0, []⟩, ⟨0, []⟩⟩ [] =
    .accepted .procUnavail := by decide +kernel
example : serverReply nfs ⟨1, 2, 100005, 3, 0, ⟨0, []⟩, ⟨0, []⟩⟩ [] =
    .accepted .progUnavail := by decide +kernel
example : serverReply ⟨100003, 3, 3, fun _ => some fun bs => bs.length == 4⟩
    ⟨1, 2, 100003, 3, 6, ⟨0, []⟩, ⟨0, []⟩⟩ [] = .accepted .garbageArgs := by decide +kernel
example : serverReply nfs ⟨1, 2, 100003, 3, 6, ⟨0, []⟩, ⟨0, []⟩⟩ [] = .accepted .success := by
  decide +kernel

-- Appendix A: at most 255 machine-name bytes and 16 groups.
example : (decAuthSys (be32 0 ++ encVar (zeros 255) ++ be32 0 ++ be32 0 ++
    encUIntArray (List.replicate 16 1))).isSome = true := by decide +kernel
example : decAuthSys (be32 0 ++ encVar (zeros 256) ++ be32 0 ++ be32 0 ++ encUIntArray []) =
    none := by decide +kernel
example : decAuthSys (be32 0 ++ encVar [] ++ be32 0 ++ be32 0 ++
    encUIntArray (List.replicate 17 1)) = none := by decide +kernel

/-! ## RFC 1813 -/

-- §2.5: handles of 0 to 64 bytes.
example : decFh (encVar (zeros 64)) = some (zeros 64, []) := by decide +kernel
example : decFh (encVar (zeros 65)) = none := by decide +kernel

-- §3.3.6, §3.3.7: READ and WRITE arguments; `stable_how` is 0 to 2.
example : decRead (encVar [1, 2] ++ be64 7 ++ be32 9) = some (([1, 2], 7, 9), []) := by decide +kernel
example : decWrite (encVar [] ++ be64 0 ++ be32 1 ++ be32 2 ++ encVar [5]) =
    some (([], 0, 1, 2, [5]), []) := by decide +kernel
example : decWrite (encVar [] ++ be64 0 ++ be32 1 ++ be32 3 ++ encVar [5]) = none := by decide +kernel

-- §3.3.16: an entry named "." takes 24 bytes; a reply with attributes and no entries, 104.
example : (encEntry3 ⟨1, dot, 1⟩).length = 24 := by decide +kernel
example : (encReaddirResok (some ⟨2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0), (0, 0), (0, 0)⟩)
    (zeros 8) [] true).length = 104 := by decide +kernel

-- Appendix I: `dirpath<1024>`.
example : decDirpath (encVar (zeros 1025)) = none := by decide +kernel

end EdenNfsTest.Spec
