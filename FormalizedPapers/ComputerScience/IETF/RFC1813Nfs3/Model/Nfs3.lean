/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`eden/fs/nfs/NfsdRpc.h`, `eden/fs/nfs/Nfsd3.cpp`, `eden/fs/nfs/NfsDirList.h`, `eden/fs/nfs/NfsDirList.cpp`, `eden/fs/inodes/TreeInode.cpp`, `eden/fs/nfs/MountdRpc.h` (https://github.com/meta/sapling, commit c1b9fd568745556196c3dcafb9802749ae95c42a):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the GNU General Public License version 2 (https://www.gnu.org/licenses/old-licenses/gpl-2.0.html).
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Rpc

/-!
# EdenFS NFSv3 and MOUNT arguments and directory lists

* `eden/fs/nfs/NfsdRpc.h`: `XdrTrait<nfs_fh3>` and the argument structs of LOOKUP, READ,
  WRITE, READDIR and READDIRPLUS (`deserializeFh`, `deserializeLookup`, ...).
* `eden/fs/nfs/Nfsd3.cpp`: `peekInodeNumber` and the handlers' decoding (`args`).
* `eden/fs/nfs/NfsDirList.{h,cpp}`: `kNfsDirListInitialOverhead` and `NfsDirList::add`,
  with the loop of `TreeInode::readdirImpl` that calls it (`nfsReaddir`).
* `eden/fs/nfs/MountdRpc.h`: `mountres3_ok` (`serializeMountResOk`).

Directory contents, cookies (inode numbers plus 2) and attributes are inputs.
-/

namespace EdenNfs.Model

/-- A decoder whose failures carry the exception kind. -/
abbrev EDec (α : Type) := Bytes → Except Err (α × Bytes)

/-- Sequencing of decoders that can fail with an exception kind. -/
def EDec.bind {α β : Type} (p : EDec α) (f : α → EDec β) : EDec β := fun bs =>
  match p bs with
  | .ok (a, r) => f a r
  | .error e => .error e

/-- An `XdrTrait` decoder that can only throw `std::out_of_range`. -/
def lift {α : Type} (d : Dec α) : EDec α := fun bs =>
  match d bs with
  | some x => .ok x
  | none => .error .outOfRange

/-- `XdrTrait<nfs_fh3>::deserialize`: the opaque length must equal `sizeof(nfs_fh3)`, 8,
else `RpcParsingError`; then the `InodeNumber` as a `uint64_t`. -/
def deserializeFh : EDec Nat := fun bs =>
  match rd32 bs with
  | some (size, r) =>
    if size ≠ 8 then .error .parsing
    else
      match rd64 r with
      | some (ino, r') => .ok (ino, r')
      | none => .error .outOfRange
  | none => .error .outOfRange

/-- `XdrTrait<nfs_fh3>::serialize`: length 8, then the inode number. -/
def serializeFh (ino : Nat) : Bytes := be32 8 ++ be64 ino

/-- `LOOKUP3args` (`diropargs3 { nfs_fh3 dir; std::string name; }`). -/
def deserializeLookup : EDec (Nat × Bytes) :=
  EDec.bind deserializeFh fun dir => EDec.bind (lift deserializeBytes) fun name bs =>
  .ok ((dir, name), bs)

/-- `READ3args { nfs_fh3 file; uint64_t offset; uint32_t count; }`. -/
def deserializeRead : EDec (Nat × Nat × Nat) :=
  EDec.bind deserializeFh fun fh => EDec.bind (lift rd64) fun off =>
  EDec.bind (lift rd32) fun cnt bs => .ok ((fh, off, cnt), bs)

/-- `WRITE3args { nfs_fh3 file; uint64_t offset; uint32_t count; stable_how stable;
std::unique_ptr<folly::IOBuf> data; }`; `stable_how` is an unchecked enum. -/
def deserializeWrite : EDec (Nat × Nat × Nat × Nat × Bytes) :=
  EDec.bind deserializeFh fun fh => EDec.bind (lift rd64) fun off =>
  EDec.bind (lift rd32) fun cnt => EDec.bind (lift rd32) fun st =>
  EDec.bind (lift deserializeIOBuf) fun data bs => .ok ((fh, off, cnt, st, data), bs)

/-- `READDIR3args { nfs_fh3 dir; uint64_t cookie; uint64_t cookieverf; uint32_t count; }`:
the 8-byte `cookieverf3` is read as a big-endian `uint64_t`. -/
def deserializeReaddir : EDec (Nat × Nat × Nat × Nat) :=
  EDec.bind deserializeFh fun fh => EDec.bind (lift rd64) fun cookie =>
  EDec.bind (lift rd64) fun verf => EDec.bind (lift rd32) fun cnt bs =>
  .ok ((fh, cookie, verf, cnt), bs)

/-- `READDIRPLUS3args`: as READDIR with `dircount` and `maxcount`. -/
def deserializeReaddirplus : EDec (Nat × Nat × Nat × Nat × Nat) :=
  EDec.bind deserializeFh fun fh => EDec.bind (lift rd64) fun cookie =>
  EDec.bind (lift rd64) fun verf => EDec.bind (lift rd32) fun dircount =>
  EDec.bind (lift rd32) fun maxcount bs => .ok ((fh, cookie, verf, dircount, maxcount), bs)

/-- Discard the value. -/
def outcome {α : Type} : Except Err (α × Bytes) → Except Err Unit
  | .ok _ => .ok ()
  | .error e => .error e

/-- What decoding raises for procedure `proc` in `Nfsd3ServerProcessor::dispatchRpc`:
nothing for NULL and COMMIT; `peekInodeNumber` (the leading file handle; RENAME, in
`other`, peeks its whole arguments) and then the handler's decode. WRITE also raises
`std::underflow_error` when `IOBufQueue::split(count)` asks for more than the data.
`other` stands for the handlers outside this slice. -/
def args (other : Nat → Bytes → Except Err Unit) (proc : Nat) (bs : Bytes) : Except Err Unit :=
  if proc = 0 ∨ proc = 21 then .ok ()
  else if proc = 14 then other proc bs
  else
    match deserializeFh bs with
    | .error e => .error e
    | .ok _ =>
      if proc = 3 then outcome (deserializeLookup bs)
      else if proc = 6 then outcome (deserializeRead bs)
      else if proc = 7 then
        match deserializeWrite bs with
        | .ok ((_, _, cnt, _, data), _) => if cnt ≤ data.length then .ok () else .error .outOfRange
        | .error e => .error e
      else if proc = 16 then outcome (deserializeReaddir bs)
      else if proc = 17 then outcome (deserializeReaddirplus bs)
      else other proc bs

/-! ## Directory lists -/

/-- `entry3` as `NfsDirList` holds it. -/
structure DirEntry where
  /-- `fileid`. -/
  fileid : Nat
  /-- `name`. -/
  name : Bytes
  /-- `cookie`. -/
  cookie : Nat
  deriving DecidableEq, Repr

/-- `kNfsDirListInitialOverhead`. -/
def initialOverhead : Nat := 104

/-- `XdrTrait<entry3>::serializedSize`. -/
def entry3Size (name : Bytes) : Nat := 8 + serializedSizeBytes name + 8

/-- `XdrTrait<entryplus3>::serializedSize` of the entry `NfsDirList::add` builds:
`name_attributes` is the empty `post_op_attr{}` and `name_handle` the 8-byte handle. -/
def entryplus3Size (name : Bytes) : Nat := entry3Size name + 4 + (4 + (4 + 8))

/-- `NfsDirList::add`: the entry's size plus the `TRUE` before it, if it fits in what
remains; returns the new remainder. -/
def dirListAdd (plus : Bool) (remaining : Nat) (name : Bytes) : Option Nat :=
  let needed := (if plus then entryplus3Size name else entry3Size name) + 4
  if remaining < needed then none else some (remaining - needed)

/-- `readdirImpl` feeding entries to `NfsDirList::add` until one does not fit; returns the
added entries and `isEof` (every entry was added). -/
def fill (plus : Bool) : Nat → List DirEntry → List DirEntry × Bool
  | _, [] => ([], true)
  | rem, e :: es =>
    match dirListAdd plus rem e.name with
    | some rem' =>
      let r := fill plus rem' es
      (e :: r.1, r.2)
    | none => ([], false)

/-- `NfsDirList(count, listType)` then `TreeInode::nfsReaddir`: the constructor throws
`std::length_error` when `count < 104` (the handler maps it to `NFS3ERR_SERVERFAULT`).
READDIR passes `count`, READDIRPLUS passes `dircount` and never reads `maxcount`. -/
def nfsReaddir (plus : Bool) (count : Nat) (es : List DirEntry) : Option (List DirEntry × Bool) :=
  if count < initialOverhead then none else some (fill plus (count - initialOverhead) es)

/-! ## MOUNT -/

/-- `XdrTrait<mountres3_ok>::serialize` as `mount()` calls it: the root's file handle and
the one flavor `AUTH_UNIX` (1). -/
def serializeMountResOk (rootIno : Nat) : Bytes := serializeFh rootIno ++ (be32 1 ++ be32 1)

end EdenNfs.Model
