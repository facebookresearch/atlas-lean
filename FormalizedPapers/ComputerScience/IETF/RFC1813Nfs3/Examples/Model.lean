/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Nfs3

/-!
# Boundary cases of the EdenFS model
-/

namespace EdenNfsTest.Model

open EdenNfs EdenNfs.Model
open scoped EdenNfs

set_option synthInstance.maxSize 512

-- `std::array<uint8_t, N>`: size `N`, encoding `roundUp N`.
example : serializedSizeFixedArray 6 = 6 ∧ (serializeFixed (zeros 6)).length = 8 := by decide +kernel
example : serializedSizeFixedArray 8 = (serializeFixed (zeros 8)).length := by decide +kernel

-- Padding is skipped unread; booleans are any nonzero `int32_t`.
example : deserializeFixedArray 3 [1, 2, 3, 7] = some ([1, 2, 3], []) := by decide +kernel
example : deserializeBytes (be32 1 ++ [5, 9, 9, 9]) = some ([5], []) := by decide +kernel
example : deserializeBool (be32 2) = some (true, []) := by decide +kernel

-- `checkLength` and `checkCount` reject a length the bytes cannot hold.
example : deserializeBytes (be32 5 ++ [1, 2, 3, 4]) = none := by decide +kernel
example : deserializeUIntVector (be32 2 ++ be32 1) = none := by decide +kernel

-- Record marking: two fragments, an incomplete record, and the remainder.
example : readRequest (be32 2 ++ [1, 2] ++ be32 (2147483648 + 1) ++ [3] ++ [9]) =
    some ([1, 2, 3], [9]) := by decide +kernel
example : readRequest (be32 (2147483648 + 2) ++ [1]) = none := by decide +kernel
example : readRequest (be32 (2147483648 + 1) ++ [3, 4]) = some ([3], [4]) := by decide +kernel

-- `peekRpcCallHeader` needs 28 bytes, CALL and RPC version 2.
example : peekRpcCallHeader (zeros 27) = none := by decide +kernel
example : peekRpcCallHeader (be32 0 ++ be32 5 ++ be32 0 ++ be32 2 ++ be32 0 ++ be32 0 ++ be32 6) =
    some (5, 6) := by decide +kernel
example : peekRpcCallHeader (be32 0 ++ be32 5 ++ be32 1 ++ be32 2 ++ be32 0 ++ be32 0 ++ be32 6) =
    none := by decide +kernel

-- `parseAuthSysCreds` bounds: 255 name bytes, 16 groups.
example : (parseAuthSys (be32 0 ++ be32 255 ++ zeros 256 ++ be32 0 ++ be32 0 ++ be32 0)).isSome =
    true := by decide +kernel
example : parseAuthSys (be32 0 ++ be32 256 ++ zeros 256 ++ be32 0 ++ be32 0 ++ be32 0) = none := by
  decide +kernel
example : parseAuthSys (be32 0 ++ be32 0 ++ be32 0 ++ be32 0 ++ be32 17 ++ zeros 68) = none := by
  decide +kernel

-- File handles: only length 8 decodes.
example : (deserializeFh (be32 8 ++ be64 42)).toOption = some (42, []) := by decide +kernel
example : deserializeFh (be32 0) = .error .parsing := by decide +kernel
example : deserializeFh (be32 64 ++ zeros 64) = .error .parsing := by decide +kernel
example : deserializeFh (be32 8 ++ zeros 7) = .error .outOfRange := by decide +kernel

-- `NfsDirList`: 104 bytes of overhead, then 28 for ".".
example : nfsReaddir false 132 [⟨1, [46], 1⟩] = some ([⟨1, [46], 1⟩], true) := by decide +kernel
example : nfsReaddir false 131 [⟨1, [46], 1⟩] = some ([], false) := by decide +kernel
example : nfsReaddir true 152 [⟨1, [46], 1⟩] = some ([⟨1, [46], 1⟩], true) := by decide +kernel

-- NFS COMMIT is unavailable on the slow and the fast path.
/-- An NFS version 3 call header for procedure `proc` with AUTH_NONE credentials. -/
def nfsCall (proc : Nat) : Bytes :=
  be32 1 ++ be32 0 ++ be32 2 ++ be32 100003 ++ be32 3 ++ be32 proc ++ be32 0 ++ be32 0 ++
    be32 0 ++ be32 0

example : nfsd3Reply 0 (fun _ _ => .ok ()) (nfsCall 21) = .accepted 3 none := by decide +kernel
example : nfsd3Request true 0 (fun _ _ => .ok ()) (be32 (2147483648 + 40) ++ nfsCall 21) =
    .accepted 3 none := by decide +kernel

-- MOUNT: MNT decodes its path; DUMP, UMNT and UMNTALL are unavailable; only version 3.
/-- A MOUNT call header for version `vers` and procedure `proc`, then `params`. -/
def mnt (vers proc : Nat) (params : Bytes) : Bytes :=
  be32 1 ++ be32 0 ++ be32 2 ++ be32 100005 ++ be32 vers ++ be32 proc ++ be32 0 ++ be32 0 ++
    be32 0 ++ be32 0 ++ params

example : mountdReply (mnt 3 1 (be32 2 ++ [47, 120, 0, 0])) = .accepted 0 none := by decide +kernel
example : mountdReply (mnt 3 1 (be32 9)) = .accepted 5 none := by decide +kernel
example : mountdReply (mnt 3 2 []) = .accepted 3 none := by decide +kernel
example : mountdReply (mnt 3 3 []) = .accepted 3 none := by decide +kernel
example : mountdReply (mnt 3 4 []) = .accepted 3 none := by decide +kernel
example : mountdReply (mnt 1 0 []) = .accepted 2 (some (3, 3)) := by decide +kernel

end EdenNfsTest.Model
