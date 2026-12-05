/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Nfs3
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Nfs3
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Relation.Rpc

/-!
# EdenFS NFSv3 and MOUNT against RFC 1813

* File handles: EdenFS issues the RFC encoding of an 8-byte opaque (`serializeFh_eq`) and
  decodes every 8-byte handle (`deserializeFh_of_decFh`); any other length up to 64, which
  RFC 1813 decodes, raises `RpcParsingError` and so `GARBAGE_ARGS`
  (`deserializeFh_other_length`).
* Arguments: on every input RFC 1813 decodes with an 8-byte handle, EdenFS decodes the same
  READ, LOOKUP, WRITE, READDIR and READDIRPLUS arguments (`deserializeRead_of_decRead`, ...).
  It also accepts a WRITE `stable` outside `stable_how` (`write_stable_unchecked`).
* READDIR: every list `NfsDirList` accepts encodes within `count`
  (`readdir_fits`). READDIRPLUS: the accounting counts empty attributes against
  `dircount` and never reads `maxcount`, so the reply can exceed `maxcount`
  (`readdirplus_exceeds_maxcount`).
* A `count` below 104 makes `NfsDirList` throw, and a `count` too small for one entry gives
  an empty listing that is not at its end (`readdir_count_too_small`).
-/

namespace EdenNfs.Relation

open EdenNfs.Spec EdenNfs.Model

theorem EDec.bind_ok {α β : Type} {p : EDec α} {f : α → EDec β} {bs : Bytes} {a : α} {r : Bytes}
    (h : p bs = .ok (a, r)) : EDec.bind p f bs = f a r := by
  simp [EDec.bind, h]

theorem lift_some {α : Type} {d : Dec α} {bs : Bytes} {a : α} {r : Bytes}
    (h : d bs = some (a, r)) : lift d bs = .ok (a, r) := by
  simp [lift, h]

/-! ## File handles -/

theorem serializeFh_eq (ino : Nat) : serializeFh ino = encVar (be64 ino) := by
  simp [serializeFh, encVar, encFixed, be64_length, pad, zeros]

theorem rd64_of_length {fh : Bytes} (h8 : fh.length = 8) (r : Bytes) :
    ∃ ino, rd64 (fh ++ r) = some (ino, r) ∧ rd64 fh = some (ino, []) := by
  match fh, h8 with
  | [a, b, c, d, e, f, g, i], _ => exact ⟨_, rfl, rfl⟩

theorem deserializeFh_of_decFh {bs fh r : Bytes} (h : decFh bs = some (fh, r))
    (h8 : fh.length = 8) : ∃ ino, rd64 fh = some (ino, []) ∧ deserializeFh bs = .ok (ino, r) := by
  obtain ⟨rfl, -⟩ := decVar_eq_some h
  obtain ⟨ino, h1, h2⟩ := rd64_of_length h8 r
  refine ⟨ino, h2, ?_⟩
  have e : encVar fh ++ r = be32 8 ++ (fh ++ r) := by
    simp [encVar, encFixed, h8, pad, zeros]
  rw [e, deserializeFh, rd32_be32 (by decide)]
  dsimp only
  rw [ite_eq_right (by decide), h1]

/-- A handle of any other length up to `NFS3_FHSIZE` decodes per RFC 1813 and raises
`RpcParsingError` in EdenFS. -/
theorem deserializeFh_other_length (fh r : Bytes) (h64 : fh.length ≤ 64) (h8 : fh.length ≠ 8) :
    decFh (encVar fh ++ r) = some (fh, r) ∧ deserializeFh (encVar fh ++ r) = .error .parsing := by
  have h32 : fh.length < 2 ^ 32 := by omega
  refine ⟨decVar_encVar fh r h64 h32, ?_⟩
  rw [encVar, List.append_assoc, deserializeFh, rd32_be32 h32]
  dsimp only
  rw [ite_eq_left h8]

/-! ## Arguments -/

theorem deserializeRead_of_decRead {bs fh r : Bytes} {off cnt : Nat}
    (h : decRead bs = some ((fh, off, cnt), r)) (h8 : fh.length = 8) :
    ∃ ino, rd64 fh = some (ino, []) ∧ deserializeRead bs = .ok ((ino, off, cnt), r) := by
  obtain ⟨fh', r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨off', r2, h2, h⟩ := Dec.bind_eq_some h
  obtain ⟨cnt', r3, h3, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ino, hi, hf⟩ := deserializeFh_of_decFh h1 h8
  exact ⟨ino, hi, by rw [deserializeRead, EDec.bind_ok hf, EDec.bind_ok (lift_some h2),
    EDec.bind_ok (lift_some h3)]⟩

theorem deserializeLookup_of_decLookup {bs fh name r : Bytes}
    (h : decLookup bs = some ((fh, name), r)) (h8 : fh.length = 8) :
    ∃ ino, rd64 fh = some (ino, []) ∧ deserializeLookup bs = .ok ((ino, name), r) := by
  obtain ⟨fh', r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨nm, r2, h2, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ino, hi, hf⟩ := deserializeFh_of_decFh h1 h8
  exact ⟨ino, hi, by rw [deserializeLookup, EDec.bind_ok hf,
    EDec.bind_ok (lift_some (deserializeBytes_of_decVar h2))]⟩

theorem deserializeWrite_of_decWrite {bs fh data r : Bytes} {off cnt st : Nat}
    (h : decWrite bs = some ((fh, off, cnt, st, data), r)) (h8 : fh.length = 8) :
    ∃ ino, rd64 fh = some (ino, []) ∧
      deserializeWrite bs = .ok ((ino, off, cnt, st, data), r) := by
  obtain ⟨fh', r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨off', r2, h2, h⟩ := Dec.bind_eq_some h
  obtain ⟨cnt', r3, h3, h⟩ := Dec.bind_eq_some h
  obtain ⟨st', r4, h4, h⟩ := Dec.bind_eq_some h
  have h4' : rd32 r3 = some (st', r4) := by
    unfold decEnum at h4; split at h4
    · rename_i v r' hv; split at h4
      · simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4; exact hv
      · exact absurd h4 (by simp)
    · exact absurd h4 (by simp)
  obtain ⟨data', r5, h5, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ino, hi, hf⟩ := deserializeFh_of_decFh h1 h8
  refine ⟨ino, hi, ?_⟩
  rw [deserializeWrite, EDec.bind_ok hf, EDec.bind_ok (lift_some h2), EDec.bind_ok (lift_some h3),
    EDec.bind_ok (lift_some h4'), deserializeIOBuf_eq,
    EDec.bind_ok (lift_some (deserializeBytes_of_decVar h5))]

/-- EdenFS reads `cookieverf3` (`opaque[8]`) as the big-endian `uint64_t` of its bytes. -/
theorem rd64_of_decFixed8 {bs verf r : Bytes} (h : decFixed 8 bs = some (verf, r)) :
    ∃ v, rd64 bs = some (v, r) ∧ rd64 verf = some (v, []) := by
  obtain ⟨rfl, h8⟩ := decFixed_eq_some h
  have e : encFixed verf ++ r = verf ++ r := by simp [encFixed, h8, pad, zeros]
  rw [e]
  exact rd64_of_length h8 r

theorem deserializeReaddir_of_decReaddir {bs fh verf r : Bytes} {cookie cnt : Nat}
    (h : decReaddir bs = some ((fh, cookie, verf, cnt), r)) (h8 : fh.length = 8) :
    ∃ ino v, rd64 fh = some (ino, []) ∧ rd64 verf = some (v, []) ∧
      deserializeReaddir bs = .ok ((ino, cookie, v, cnt), r) := by
  obtain ⟨fh', r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨ck, r2, h2, h⟩ := Dec.bind_eq_some h
  obtain ⟨vf, r3, h3, h⟩ := Dec.bind_eq_some h
  obtain ⟨cn, r4, h4, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ino, hi, hf⟩ := deserializeFh_of_decFh h1 h8
  obtain ⟨v, hv, hv'⟩ := rd64_of_decFixed8 h3
  exact ⟨ino, v, hi, hv', by rw [deserializeReaddir, EDec.bind_ok hf, EDec.bind_ok (lift_some h2),
    EDec.bind_ok (lift_some hv), EDec.bind_ok (lift_some h4)]⟩

theorem deserializeReaddirplus_of_decReaddirplus {bs fh verf r : Bytes} {cookie dc mc : Nat}
    (h : decReaddirplus bs = some ((fh, cookie, verf, dc, mc), r)) (h8 : fh.length = 8) :
    ∃ ino v, rd64 fh = some (ino, []) ∧ rd64 verf = some (v, []) ∧
      deserializeReaddirplus bs = .ok ((ino, cookie, v, dc, mc), r) := by
  obtain ⟨fh', r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨ck, r2, h2, h⟩ := Dec.bind_eq_some h
  obtain ⟨vf, r3, h3, h⟩ := Dec.bind_eq_some h
  obtain ⟨d, r4, h4, h⟩ := Dec.bind_eq_some h
  obtain ⟨m, r5, h5, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  obtain ⟨ino, hi, hf⟩ := deserializeFh_of_decFh h1 h8
  obtain ⟨v, hv, hv'⟩ := rd64_of_decFixed8 h3
  exact ⟨ino, v, hi, hv', by rw [deserializeReaddirplus, EDec.bind_ok hf,
    EDec.bind_ok (lift_some h2), EDec.bind_ok (lift_some hv), EDec.bind_ok (lift_some h4),
    EDec.bind_ok (lift_some h5)]⟩

set_option synthInstance.maxSize 512 in
/-- A `stable` value outside `stable_how` is decoded and retained in `args.stable`. The
theorem covers the decoder; the WRITE handler replies `committed = FILE_SYNC` whatever the
value (Nfsd3.cpp:1010-1020). -/
theorem write_stable_unchecked :
    let bs := serializeFh 1 ++ be64 0 ++ be32 0 ++ be32 3 ++ be32 0
    decWrite bs = none ∧ (deserializeWrite bs).toOption = some ((1, 0, 0, 3, []), []) := by
  constructor <;> decide

/-! ## Directory lists -/

/-- The bytes `fill` charges for the entries it adds. -/
def charged (plus : Bool) (es : List DirEntry) : Nat :=
  (es.map fun e => (if plus then entryplus3Size e.name else entry3Size e.name) + 4).sum

theorem dirListAdd_some {plus : Bool} {rem rem' : Nat} {name : Bytes}
    (h : dirListAdd plus rem name = some rem') :
    rem' + ((if plus then entryplus3Size name else entry3Size name) + 4) = rem := by
  unfold dirListAdd at h
  generalize (if plus = true then entryplus3Size name else entry3Size name) + 4 = needed at h ⊢
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; omega

theorem fill_charged (plus : Bool) (rem : Nat) (es : List DirEntry) :
    charged plus (fill plus rem es).1 ≤ rem := by
  induction es generalizing rem with
  | nil => simp [fill, charged]
  | cons e es ih =>
    unfold fill
    split
    · rename_i rem' h
      have h1 := dirListAdd_some h
      have h2 := ih rem'
      simp only [charged, List.map_cons, List.sum_cons] at h2 ⊢
      omega
    · simp [charged]

/-- An `NfsDirList` entry as RFC 1813's `entry3`. -/
def toEntry (e : DirEntry) : Entry := ⟨e.fileid, e.name, e.cookie⟩

theorem entry3Size_eq (e : DirEntry) : entry3Size e.name = (encEntry3 (toEntry e)).length := by
  rw [encEntry3_length, entry3Size, serializedSizeBytes, roundUp_eq]; simp [toEntry]; omega

theorem encReaddirResok_length (a : Option Fattr3) (verf : Bytes) (es : List Entry) (eof : Bool)
    (hv : verf.length = 8) :
    (encReaddirResok a verf es eof).length =
      (if a.isSome then 88 else 4) + 8 + (4 + (es.map fun e => 4 + (encEntry3 e).length).sum) + 4 := by
  simp only [encReaddirResok, List.length_append, encPostOpAttr_length, encList_length]
  rw [encFixed_length, hv]; rfl

/-- §3.3.16: whatever READDIR returns encodes within `count`, with or without the
directory's attributes. -/
theorem readdir_fits (count : Nat) (es added : List DirEntry) (eof : Bool)
    (h : nfsReaddir false count es = some (added, eof)) (dirAttr : Option Fattr3) (verf : Bytes)
    (hv : verf.length = 8) :
    readdirFits count dirAttr verf (added.map toEntry) eof := by
  unfold nfsReaddir at h
  split at h
  · exact absurd h (by simp)
  · rename_i hc
    simp only [Option.some.injEq] at h
    have hch := fill_charged false (count - initialOverhead) es
    rw [h] at hch
    dsimp only at hch
    have hsum : ((added.map toEntry).map fun e => 4 + (encEntry3 e).length).sum =
        charged false added := by
      rw [List.map_map]
      unfold charged
      congr 1
      apply List.map_congr_left
      intro e _
      simp only [Function.comp_apply, Bool.false_eq_true, ite_false]
      rw [entry3Size_eq]; omega
    unfold readdirFits
    rw [encReaddirResok_length _ _ _ _ hv, hsum]
    unfold initialOverhead at hc hch
    split <;> omega

/-- A listing `readdirImpl` can produce for the root: "." and ".." (fileid 1, cookies 1 and
2), then 82 distinct one- and two-byte names, each entry's cookie its fileid plus 2 (the
offset `readdirImpl` passes, TreeInode.cpp:3878-3879). -/
def shortListing : List DirEntry :=
  ⟨1, [46], 1⟩ :: ⟨1, [46, 46], 2⟩ :: (List.range 82).map fun i =>
    ⟨i + 3, if i < 26 then [UInt8.ofNat (97 + i)]
      else [UInt8.ofNat (97 + i % 26), UInt8.ofNat (48 + i / 26)], i + 5⟩

/-- The first 83 entries of `shortListing` as READDIRPLUS entries with attributes and a
handle. -/
def shortReply (attr : Fattr3) (fh : Bytes) : List (Entry × Option Fattr3 × Option Bytes) :=
  (shortListing.take 83).map fun e => (toEntry e, some attr, some fh)

/-- §3.3.17: with `dircount = maxcount = 4096` (a Linux client sends `dircount = maxcount`),
`NfsDirList` accepts the first 83 entries of `shortListing`; with their attributes and handles
filled in, as `readdirplus` does when each `getattr` succeeds, the reply is 11060 bytes. -/
theorem readdirplus_exceeds_maxcount (attr : Fattr3) (fh : Bytes) (hfh : fh.length = 8)
    (verf : Bytes) (hv : verf.length = 8) :
    nfsReaddir true 4096 shortListing = some (shortListing.take 83, false) ∧
    (encReaddirplusResok (some attr) verf (shortReply attr fh) false).length = 11060 ∧
    ¬ readdirplusFits 4096 (some attr) verf (shortReply attr fh) false := by
  have hn : ∀ e ∈ shortListing.take 83, roundUp e.name.length = 4 := by decide +kernel
  have he : ∀ x ∈ shortReply attr fh, 4 + (encEntryplus3 x).length = 132 := by
    intro x hx
    obtain ⟨e, hmem, rfl⟩ := List.mem_map.1 hx
    rw [encEntryplus3, List.length_append, List.length_append, encEntry3_length,
      encPostOpAttr_length, encOptional, List.length_append, encVar_length, hfh]
    have h4 : roundUp (toEntry e).name.length = 4 := hn e hmem
    rw [h4]
    rfl
  have hl : (shortReply attr fh).length = 83 := by
    rw [shortReply, List.length_map]
    decide +kernel
  have hmap : (shortReply attr fh).map (fun x => 4 + (encEntryplus3 x).length) =
      List.replicate 83 132 := by
    rw [List.eq_replicate_iff, List.length_map]
    refine ⟨hl, ?_⟩
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact he x hx
  have hlen : (encReaddirplusResok (some attr) verf (shortReply attr fh) false).length =
      11060 := by
    rw [encReaddirplusResok, List.length_append, List.length_append, List.length_append,
      encPostOpAttr_length, encList_length, hmap, List.sum_replicate_nat, encFixed_length, hv]
    simp only [Option.isSome_some, ite_true]
    have h4 : (encBool false).length = 4 := rfl
    have h8 : roundUp 8 = 8 := rfl
    rw [h4, h8]
  refine ⟨by decide +kernel, hlen, ?_⟩
  unfold readdirplusFits; rw [hlen]; decide

/-- READDIR with `count` below the fixed overhead makes `NfsDirList` throw (`none`); with
room for the overhead but not for ".", the listing is empty and not at its end. -/
theorem readdir_count_too_small :
    let dot : DirEntry := ⟨1, [46], 1⟩
    nfsReaddir false 103 [dot] = none ∧ nfsReaddir false 131 [dot] = some ([], false) := by
  constructor <;> decide

/-! ## Fixed opaque data, MOUNT, and reply status -/

/-- `createverf3` (`N = 8`), the only `std::array<uint8_t, N>` in the server, is sized
correctly. -/
theorem createverf3_size (v : Bytes) (hv : v.length = 8) :
    serializedSizeFixedArray v.length = (serializeFixed v).length :=
  (serializedSizeFixedArray_eq_iff v).mpr (by rw [hv])

theorem serializeMountResOk_eq (ino : Nat) :
    serializeMountResOk ino = encMountResOk (be64 ino) [1] := by
  simp [serializeMountResOk, encMountResOk, serializeFh_eq, encUIntArray]

/-- MNT takes a path longer than `MNTPATHLEN`. -/
theorem dirpath_over_max (p r : Bytes) (h32 : p.length < 2 ^ 32) (hm : 1024 < p.length) :
    decDirpath (encVar p ++ r) = none ∧ deserializeBytes (encVar p ++ r) = some (p, r) :=
  deserializeBytes_over_max p r h32 hm

/-- READ arguments that stop after the file handle: RFC 5531 says `GARBAGE_ARGS`
("procedure can't decode params"); EdenFS's cursor throws `std::out_of_range`, which
becomes `SYSTEM_ERR`. A 16-byte handle, which RFC 1813 decodes, gets `GARBAGE_ARGS`
(`RpcParsingError`). -/
theorem read_truncated_system_err :
    decRead (serializeFh 5) = none ∧
    nfsd3Reply 0 (args fun _ _ => .ok ()) (callMsg 0 100003 3 6 ++ serializeFh 5) =
      .accepted 5 none ∧
    nfsd3Reply 0 (args fun _ _ => .ok ())
      (callMsg 0 100003 3 6 ++ encVar (zeros 16) ++ be64 0 ++ be32 9) = .accepted 4 none := by
  refine ⟨by decide, by decide, by decide⟩

end EdenNfs.Relation
