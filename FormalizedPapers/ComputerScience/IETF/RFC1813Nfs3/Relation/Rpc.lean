/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Rpc
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Rpc
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Relation.Xdr

/-!
# EdenFS ONC RPC against RFC 5531

* Record marking: on every byte stream, EdenFS extracts the same call message and leaves
  the same rest as §11 (`readRequest_eq`); with no fragment or record size limit in
  either.
* `serializeReply` emits the §9 accepted reply with an `AUTH_NONE` verifier
  (`serializeReply_eq`).
* The call-header decoder accepts every §9 call with the same fields
  (`deserializeCall_of_decCall`), and also messages whose `mtype` is REPLY and credentials
  over 400 bytes, and credentials of unlisted flavors (`reply_mtype_accepted`,
  `deserializeOpaqueAuth_over_max`, `deserializeOpaqueAuth_unlisted_flavor`).
* `parseAuthSys` accepts every Appendix A AUTH_SYS body with the same fields
  (`parseAuthSys_of_decAuthSys`), and `parseAuthSysCreds` ignores other flavors.
* The nfsd3 fast path answers NULL without checking the program number, version or access policy
  (`fastpath_wrong_program`).
-/

namespace EdenNfs.Relation

open EdenNfs.Spec EdenNfs.Model

/-! ## Record marking -/

theorem drop_be32 (v x : Nat) (r : Bytes) : (be32 v ++ r).drop (4 + x) = r.drop x := by
  rw [show 4 + x = (be32 v).length + x from rfl]; exact List.drop_length_add_append x

theorem take_be32 (v x : Nat) (r : Bytes) : (be32 v ++ r).take (4 + x) = be32 v ++ r.take x := by
  rw [show 4 + x = (be32 v).length + x from rfl]; exact List.take_length_add_append x

theorem scan_spec (fuel : Nat) (bs : Bytes) {n c : Nat} (h : scan fuel bs = some (n, c)) :
    readFragments fuel bs = some (coalesce fuel bs, bs.drop n) ∧ 4 * c ≤ n ∧ 1 ≤ c ∧
      n ≤ bs.length ∧ (c = 1 → (bs.take n).drop 4 = coalesce fuel bs) ∧
      ∀ fuel', c ≤ fuel' → ∀ t, coalesce fuel' (bs.take n ++ t) = coalesce fuel bs := by
  induction fuel generalizing bs n c with
  | zero => simp [scan] at h
  | succ k ih =>
    unfold scan at h
    split at h
    · rename_i hd r hrd
      have h32 := rd32_lt hrd
      have hbs := rd32_eq_some hrd
      have hl2 : hd % lastBit = fragLen hd := by unfold lastBit; rw [fragLen_eq]
      subst hbs
      split at h
      · rename_i hle
        have hlt : (r.take (fragLen hd)).length = fragLen hd := by simp; omega
        split at h
        · rename_i hlast
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hl : lastBit ≤ hd := by
            have := (isLast_iff hd h32).mp hlast; unfold lastBit; exact this
          have ec : coalesce (k + 1) (be32 hd ++ r) = r.take (fragLen hd) := by
            rw [coalesce, rd32_be32 h32]; dsimp only; rw [hlast]; simp
          refine ⟨?_, by omega, by omega, ?_, ?_, ?_⟩
          · rw [readFragments, rd32_be32 h32]; dsimp only
            rw [hl2]; unfold split?; rw [ite_eq_left hle]; dsimp only
            rw [ite_eq_left hl, ec, drop_be32]
          · simp only [List.length_append, be32_length]; omega
          · intro _; rw [ec, take_be32, List.drop_left' (be32_length hd)]
          · intro fuel' hf t
            obtain ⟨k', rfl⟩ : ∃ k', fuel' = k' + 1 := ⟨fuel' - 1, by omega⟩
            rw [ec, take_be32, List.append_assoc, coalesce, rd32_be32 h32]; dsimp only
            rw [hlast, List.take_left' hlt]; simp
        · rename_i hlast
          split at h
          · rename_i n' c' hs
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hl : ¬ lastBit ≤ hd := fun c =>
              hlast ((isLast_iff hd h32).mpr (by unfold lastBit at c; exact c))
            obtain ⟨ihr, ih4, ih1, ihn, -, ihc⟩ := ih (r.drop (fragLen hd)) hs
            have hf : isLast hd = false := by simpa using hlast
            have ec : coalesce (k + 1) (be32 hd ++ r) =
                r.take (fragLen hd) ++ coalesce k (r.drop (fragLen hd)) := by
              rw [coalesce, rd32_be32 h32]; dsimp only; rw [hf]; simp
            have e4 : 4 + fragLen hd + n' = 4 + (fragLen hd + n') := by omega
            refine ⟨?_, by omega, by omega, ?_, by intro c; omega, ?_⟩
            · rw [readFragments, rd32_be32 h32]; dsimp only
              rw [hl2]; unfold split?; rw [ite_eq_left hle]; dsimp only
              rw [ite_eq_right hl, ihr, ec, e4, drop_be32]; dsimp only
              simp [List.drop_drop]
            · simp only [List.length_append, be32_length, List.length_drop] at ihn ⊢; omega
            · intro fuel' hf' t
              obtain ⟨k', rfl⟩ : ∃ k', fuel' = k' + 1 := ⟨fuel' - 1, by omega⟩
              rw [ec, e4, take_be32, List.take_add, List.append_assoc, List.append_assoc,
                coalesce, rd32_be32 h32]
              dsimp only
              rw [hf, List.take_left' hlt, List.drop_left' hlt]
              simp only [Bool.false_eq_true, ite_false]
              rw [ihc k' (by omega) t]
          · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem scan_none_spec (fuel : Nat) (bs : Bytes) (h : scan fuel bs = none) :
    readFragments fuel bs = none := by
  induction fuel generalizing bs with
  | zero => rfl
  | succ k ih =>
    unfold scan at h
    rw [readFragments]
    split at h
    · rename_i hd r hrd
      have h32 := rd32_lt hrd
      have hl2 : hd % lastBit = fragLen hd := by unfold lastBit; rw [fragLen_eq]
      rw [hrd]; dsimp only
      rw [hl2]
      split at h
      · rename_i hle
        split at h
        · exact absurd h (by simp)
        · rename_i hlast
          have hl : ¬ lastBit ≤ hd := fun c =>
            hlast ((isLast_iff hd h32).mpr (by unfold lastBit at c; exact c))
          unfold split?; rw [ite_eq_left hle]; dsimp only
          rw [ite_eq_right hl]
          split at h
          · exact absurd h (by simp)
          · rename_i hs; rw [ih _ hs]
      · rename_i hle
        unfold split?; rw [ite_eq_right hle]
    · rename_i hrd; rw [hrd]

/-- §11 on every stream: EdenFS reads the same message and leaves the same rest. -/
theorem readRequest_eq (buf : Bytes) : readRequest buf = readRecord buf := by
  unfold readRequest readRecord
  split
  · rename_i n c hs
    obtain ⟨hr, h4, h1, hn, hone, hc⟩ := scan_spec _ _ hs
    rw [hr]
    by_cases hc1 : c = 1
    · simp [hc1, hone hc1]
    · have := hc (buf.take n).length (by simp; omega) []
      rw [List.append_nil] at this
      dsimp only
      rw [ite_eq_right hc1, this]
  · rename_i hs
    rw [scan_none_spec _ _ hs]

/-- The round trip, for EdenFS: a stream that starts with a record yields its data. -/
theorem readRequest_encRecord (init : List Bytes) (last rest : Bytes)
    (hi : ∀ d ∈ init, d.length < lastBit) (hl : last.length < lastBit) :
    readRequest (encRecord init last ++ rest) = some (init.flatten ++ last, rest) := by
  rw [readRequest_eq, readRecord_encRecord init last rest hi hl]

/-! ## Replies and call headers -/

theorem serializeReply_eq (xid : Nat) :
    serializeReply xid 0 = encAccepted xid .success ∧
    serializeReply xid 1 = encAccepted xid .progUnavail ∧
    serializeReply xid 2 ++ be32 3 ++ be32 3 = encAccepted xid (.progMismatch 3 3) ∧
    serializeReply xid 3 = encAccepted xid .procUnavail ∧
    serializeReply xid 4 = encAccepted xid .garbageArgs ∧
    serializeReply xid 5 = encAccepted xid .systemErr := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [serializeReply, encAccepted, encAcceptStat, List.append_assoc]
  rfl

theorem deserializeOpaqueAuth_of_decOpaqueAuth {bs r : Bytes} {a : OpaqueAuth}
    (h : decOpaqueAuth bs = some (a, r)) :
    deserializeOpaqueAuth bs = some ((a.flavor, a.body), r) := by
  obtain ⟨f, r1, h1, h2⟩ := Dec.bind_eq_some h
  obtain ⟨b, r2, h3, h4⟩ := Dec.bind_eq_some h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp [deserializeOpaqueAuth, Dec.bind, (decEnum_eq_some h1).1, deserializeBytes_of_decVar h3]

/-- EdenFS takes credential and verifier bodies of any length (§8.2: at most 400). -/
theorem deserializeOpaqueAuth_over_max (flavor : Nat) (body r : Bytes) (hf : flavor < 2 ^ 32)
    (hv : authFlavors flavor = true) (h32 : body.length < 2 ^ 32) (hm : 400 < body.length) :
    decOpaqueAuth (encOpaqueAuth ⟨flavor, body⟩ ++ r) = none ∧
    deserializeOpaqueAuth (encOpaqueAuth ⟨flavor, body⟩ ++ r) = some ((flavor, body), r) := by
  obtain ⟨hn, hy⟩ := deserializeBytes_over_max body r h32 hm
  constructor
  · rw [decOpaqueAuth, encOpaqueAuth, List.append_assoc,
      Dec.bind_some (decEnum_some (rd32_be32 hf _) hv), Dec.bind_none hn]
  · rw [deserializeOpaqueAuth, encOpaqueAuth, List.append_assoc, Dec.bind_some (rd32_be32 hf _),
      Dec.bind_some hy]

/-- EdenFS takes credentials of any flavor word, including ones RFC 5531 does not assign
(here `0xffffffff`, `-1` as a signed `int`). -/
theorem deserializeOpaqueAuth_unlisted_flavor :
    decOpaqueAuth (be32 4294967295 ++ encVar []) = none ∧
    deserializeOpaqueAuth (be32 4294967295 ++ encVar []) = some ((4294967295, []), []) := by
  constructor <;> decide

/-- Every §9 call decodes in EdenFS with the same fields (and `mtype` CALL). -/
theorem deserializeCall_of_decCall {bs r : Bytes} {c : Call} (h : decCall bs = some (c, r)) :
    deserializeCall bs = some (⟨c.xid, 0, c.rpcvers, c.prog, c.vers, c.proc,
      (c.cred.flavor, c.cred.body), (c.verf.flavor, c.verf.body)⟩, r) := by
  obtain ⟨xid, r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨mtype, r2, h2, h⟩ := Dec.bind_eq_some h
  by_cases hm : mtype = 0
  · subst hm
    simp only [ne_eq, not_true_eq_false, ite_false] at h
    obtain ⟨rv, r3, h3, h⟩ := Dec.bind_eq_some h
    obtain ⟨pg, r4, h4, h⟩ := Dec.bind_eq_some h
    obtain ⟨vs, r5, h5, h⟩ := Dec.bind_eq_some h
    obtain ⟨pc, r6, h6, h⟩ := Dec.bind_eq_some h
    obtain ⟨cr, r7, h7, h⟩ := Dec.bind_eq_some h
    obtain ⟨vf, r8, h8, h⟩ := Dec.bind_eq_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [deserializeCall, Dec.bind, h1, h2, h3, h4, h5, h6,
      deserializeOpaqueAuth_of_decOpaqueAuth h7, deserializeOpaqueAuth_of_decOpaqueAuth h8]
  · simp [hm] at h

/-! ## AUTH_SYS -/

theorem padAmount_eq (n : Nat) : (if n % 4 = 0 then 0 else 4 - n % 4) = pad n := by
  unfold pad; split <;> omega

/-- Every Appendix A AUTH_SYS body decodes in EdenFS with the same fields. -/
theorem parseAuthSys_of_decAuthSys {bs r : Bytes} {a : AuthSys} (h : decAuthSys bs = some (a, r)) :
    parseAuthSys bs = some ((a.stamp, a.machinename, a.uid, a.gid, a.gids), r) := by
  obtain ⟨stamp, r1, h1, h⟩ := Dec.bind_eq_some h
  obtain ⟨name, r2, h2, h⟩ := Dec.bind_eq_some h
  obtain ⟨uid, r3, h3, h⟩ := Dec.bind_eq_some h
  obtain ⟨gid, r4, h4, h⟩ := Dec.bind_eq_some h
  obtain ⟨gids, r5, h5, h⟩ := Dec.bind_eq_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hr1, hlen⟩ := decVar_eq_some h2
  have h32 : name.length < 2 ^ 32 := by omega
  unfold decUIntArray at h5
  split at h5
  · rename_i n r4' h6
    split at h5
    · rename_i hn
      have e1 : r1 = be32 name.length ++ (name ++ (zeros (pad name.length) ++ r2)) := by
        rw [hr1]; simp [encVar, encFixed]
      have hz : (zeros (pad name.length)).length = pad name.length := by simp [zeros]
      rw [parseAuthSys, Dec.bind_some h1, e1, Dec.bind_some (rd32_be32 h32 _)]
      rw [ite_eq_right (by omega)]
      rw [Dec.bind_some (split?_append name _)]
      have hs : (fun bs => (skip (if name.length % 4 = 0 then 0 else 4 - name.length % 4) bs).map ((), ·))
          (zeros (pad name.length) ++ r2) = some ((), r2) := by
        simp only [padAmount_eq, skip, List.length_append, hz]
        simp [List.drop_left' hz]
      rw [Dec.bind_some hs, Dec.bind_some h3, Dec.bind_some h4, Dec.bind_some h6]
      rw [ite_eq_right (by omega), deserializeUInts_eq, Dec.bind_some h5]
    · exact absurd h5 (by simp)
  · exact absurd h5 (by simp)

/-- `parseAuthSysCreds` returns `none` for every flavor but AUTH_SYS. -/
theorem parseAuthSysCreds_flavor (flavor : Nat) (body : Bytes) (h : flavor ≠ 1) :
    parseAuthSysCreds flavor body = none := by
  simp [parseAuthSysCreds, h]

/-! ## Witnesses -/

/-- A call to program `prog`, procedure `proc`, with `AUTH_NONE` credentials, as a
message with message type `mtype`. -/
def callMsg (mtype prog vers proc : Nat) : Bytes :=
  be32 7 ++ be32 mtype ++ be32 2 ++ be32 prog ++ be32 vers ++ be32 proc ++
    be32 0 ++ be32 0 ++ be32 0 ++ be32 0

/-- A message whose `mtype` is REPLY is not a call, yet EdenFS answers it as one. -/
theorem reply_mtype_accepted :
    decCall (callMsg 1 100003 3 0) = none ∧
    nfsd3Reply 0 (fun _ _ => .ok ()) (callMsg 1 100003 3 0) = .accepted 0 none := by
  constructor <;> decide

/-- With the fast path on, NULL to another program on the nfsd socket gets `SUCCESS`; RFC
5531 asks for `PROG_UNAVAIL`, which the slow path gives. -/
theorem fastpath_wrong_program :
    let record := be32 (lastBit + 40) ++ callMsg 0 100005 3 0
    nfsd3Request true 0 (fun _ _ => .ok ()) record = .accepted 0 none ∧
    nfsd3Request false 0 (fun _ _ => .ok ()) record = .accepted 1 none ∧
    serverReply ⟨100003, 3, 3, fun _ => some fun _ => true⟩
      ⟨7, 2, 100005, 3, 0, ⟨0, []⟩, ⟨0, []⟩⟩ [] = .accepted .progUnavail := by
  refine ⟨by decide, by decide, by decide⟩

end EdenNfs.Relation
