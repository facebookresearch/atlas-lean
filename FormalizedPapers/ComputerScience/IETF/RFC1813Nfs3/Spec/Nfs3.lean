/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Xdr

/-!
# NFS version 3 arguments, directory listings, and MOUNT (RFC 1813)

* §2.5-2.6 types and §3.3.3, §3.3.6, §3.3.7, §3.3.16, §3.3.17 arguments of LOOKUP, READ,
  WRITE, READDIR and READDIRPLUS (`decFh`, `decLookup`, `decRead`, `decWrite`,
  `decReaddir`, `decReaddirplus`).
* §3.3.16-3.3.17 reply sizes: the encoded `READDIR3resok` must fit in `count` and the
  encoded `READDIRPLUS3resok` in `maxcount`, "including all XDR overhead"
  (`encReaddirResok`, `encReaddirplusResok`).
* Appendix I MOUNT: `dirpath<1024>` (`decDirpath`) and `mountres3_ok` (`encMountResOk`).

The reply encoders describe lengths: the values of fixed-size fields do not change an
encoding's length (names and handles do), and the callers' values are assumed in range
(32- and 64-bit fields, an 8-byte cookie verifier, handles of at most 64 bytes).
-/

namespace EdenNfs.Spec

/-- §2.4 `NFS3_FHSIZE`. -/
def fhSize : Nat := 64

/-- `opaque<>` and `string<>`: the 32-bit length is the only bound. -/
def unbounded : Nat := 4294967295

/-- §2.5 `nfs_fh3`: `opaque data<NFS3_FHSIZE>`. -/
def decFh : Dec Bytes := decVar fhSize

/-- §3.3.3 `LOOKUP3args`: `diropargs3 { nfs_fh3 dir; filename3 name; }`. -/
def decLookup : Dec (Bytes × Bytes) :=
  Dec.bind decFh fun dir => Dec.bind (decVar unbounded) fun name bs => some ((dir, name), bs)

/-- §3.3.6 `READ3args`: `file`, `offset3 offset`, `count3 count`. -/
def decRead : Dec (Bytes × Nat × Nat) :=
  Dec.bind decFh fun fh => Dec.bind rd64 fun off => Dec.bind rd32 fun cnt bs =>
  some ((fh, off, cnt), bs)

/-- §3.3.7 `stable_how { UNSTABLE = 0, DATA_SYNC = 1, FILE_SYNC = 2 }`. -/
def stableHow (v : Nat) : Bool := v ≤ 2

/-- §3.3.7 `WRITE3args`: `file`, `offset`, `count`, `stable`, `opaque data<>`. -/
def decWrite : Dec (Bytes × Nat × Nat × Nat × Bytes) :=
  Dec.bind decFh fun fh => Dec.bind rd64 fun off => Dec.bind rd32 fun cnt =>
  Dec.bind (decEnum stableHow) fun st => Dec.bind (decVar unbounded) fun data bs =>
  some ((fh, off, cnt, st, data), bs)

/-- §3.3.16 `READDIR3args`: `dir`, `cookie3 cookie`, `cookieverf3 cookieverf`
(`opaque[8]`), `count3 count`. -/
def decReaddir : Dec (Bytes × Nat × Bytes × Nat) :=
  Dec.bind decFh fun fh => Dec.bind rd64 fun cookie => Dec.bind (decFixed 8) fun verf =>
  Dec.bind rd32 fun cnt bs => some ((fh, cookie, verf, cnt), bs)

/-- §3.3.17 `READDIRPLUS3args`: as READDIR with `dircount` and `maxcount`. -/
def decReaddirplus : Dec (Bytes × Nat × Bytes × Nat × Nat) :=
  Dec.bind decFh fun fh => Dec.bind rd64 fun cookie => Dec.bind (decFixed 8) fun verf =>
  Dec.bind rd32 fun dircount => Dec.bind rd32 fun maxcount bs =>
  some ((fh, cookie, verf, dircount, maxcount), bs)

/-! ## Directory listings -/

/-- §2.6 `fattr3`, field by field. -/
structure Fattr3 where
  /-- `type`, the `ftype3` value. -/
  type : Nat
  /-- `mode`. -/
  mode : Nat
  /-- `nlink`. -/
  nlink : Nat
  /-- `uid`. -/
  uid : Nat
  /-- `gid`. -/
  gid : Nat
  /-- `size`. -/
  size : Nat
  /-- `used`. -/
  used : Nat
  /-- `rdev.specdata1`. -/
  rdev1 : Nat
  /-- `rdev.specdata2`. -/
  rdev2 : Nat
  /-- `fsid`. -/
  fsid : Nat
  /-- `fileid`. -/
  fileid : Nat
  /-- `atime`: seconds and nanoseconds. -/
  atime : Nat × Nat
  /-- `mtime`: seconds and nanoseconds. -/
  mtime : Nat × Nat
  /-- `ctime`: seconds and nanoseconds. -/
  ctime : Nat × Nat

/-- §2.6: the XDR encoding of `fattr3`. -/
def encFattr3 (a : Fattr3) : Bytes :=
  be32 a.type ++ be32 a.mode ++ be32 a.nlink ++ be32 a.uid ++ be32 a.gid ++ be64 a.size ++
    be64 a.used ++ be32 a.rdev1 ++ be32 a.rdev2 ++ be64 a.fsid ++ be64 a.fileid ++
    be32 a.atime.1 ++ be32 a.atime.2 ++ be32 a.mtime.1 ++ be32 a.mtime.2 ++
    be32 a.ctime.1 ++ be32 a.ctime.2

theorem encFattr3_length (a : Fattr3) : (encFattr3 a).length = 84 := by
  simp [encFattr3, be32_length, be64_length]

/-- `post_op_attr`: optional `fattr3`. -/
def encPostOpAttr : Option Fattr3 → Bytes := encOptional encFattr3

/-- §3.3.16 `entry3` without its `nextentry` link. -/
structure Entry where
  /-- `fileid`. -/
  fileid : Nat
  /-- `name`. -/
  name : Bytes
  /-- `cookie`. -/
  cookie : Nat

/-- §3.3.16: the XDR encoding of one `entry3`, without its link. -/
def encEntry3 (e : Entry) : Bytes := be64 e.fileid ++ encVar e.name ++ be64 e.cookie

/-- An `entry3 *` list (§4.19 of RFC 4506): `TRUE` before each entry, `FALSE` at the end. -/
def encList {α : Type} (enc : α → Bytes) : List α → Bytes
  | [] => encBool false
  | e :: es => encBool true ++ enc e ++ encList enc es

/-- §3.3.16 `READDIR3resok`; the cookie verifier is 8 bytes. -/
def encReaddirResok (dirAttr : Option Fattr3) (verf : Bytes) (es : List Entry) (eof : Bool) :
    Bytes :=
  encPostOpAttr dirAttr ++ encFixed verf ++ encList encEntry3 es ++ encBool eof

/-- §3.3.17 `entryplus3` with `name_attributes` and an optional `name_handle`. -/
def encEntryplus3 (e : Entry × Option Fattr3 × Option Bytes) : Bytes :=
  encEntry3 e.1 ++ encPostOpAttr e.2.1 ++ encOptional encVar e.2.2

/-- §3.3.17 `READDIRPLUS3resok`. -/
def encReaddirplusResok (dirAttr : Option Fattr3) (verf : Bytes)
    (es : List (Entry × Option Fattr3 × Option Bytes)) (eof : Bool) : Bytes :=
  encPostOpAttr dirAttr ++ encFixed verf ++ encList encEntryplus3 es ++ encBool eof

/-- §3.3.16: "The maximum size of the READDIR3resok structure, in bytes. The size must
include all XDR overhead." -/
def readdirFits (count : Nat) (dirAttr : Option Fattr3) (verf : Bytes) (es : List Entry)
    (eof : Bool) : Prop :=
  (encReaddirResok dirAttr verf es eof).length ≤ count

/-- §3.3.17: the same bound on `READDIRPLUS3resok` with `maxcount`. -/
def readdirplusFits (maxcount : Nat) (dirAttr : Option Fattr3) (verf : Bytes)
    (es : List (Entry × Option Fattr3 × Option Bytes)) (eof : Bool) : Prop :=
  (encReaddirplusResok dirAttr verf es eof).length ≤ maxcount

theorem encEntry3_length (e : Entry) :
    (encEntry3 e).length = 20 + roundUp e.name.length := by
  simp [encEntry3, encVar_length, be64_length]; omega

theorem encPostOpAttr_length (a : Option Fattr3) :
    (encPostOpAttr a).length = if a.isSome then 88 else 4 := by
  cases a <;> simp [encPostOpAttr, encOptional, encBool, be32_length, encFattr3_length]

theorem encList_length {α : Type} (enc : α → Bytes) (es : List α) :
    (encList enc es).length = 4 + (es.map fun e => 4 + (enc e).length).sum := by
  induction es with
  | nil => simp [encList, encBool, be32_length]
  | cons e es ih => simp [encList, encBool, be32_length, ih]; omega

/-! ## MOUNT (Appendix I) -/

/-- Appendix I `MNTPATHLEN`. -/
def mntPathLen : Nat := 1024

/-- Appendix I `dirpath`: `string dirpath<MNTPATHLEN>`, the MNT argument. -/
def decDirpath : Dec Bytes := decVar mntPathLen

/-- Appendix I `mountres3_ok { fhandle3 fhandle; int auth_flavors<>; }`, with
`fhandle3` an `opaque<FHSIZE3>`. The signed `int` flavors are written as 32-bit words, the
same bytes for every flavor below 2^31. -/
def encMountResOk (fh : Bytes) (flavors : List Nat) : Bytes := encVar fh ++ encUIntArray flavors

end EdenNfs.Spec
