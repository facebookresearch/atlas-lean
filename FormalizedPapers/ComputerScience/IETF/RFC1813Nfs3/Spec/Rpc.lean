/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Spec.Xdr

/-!
# ONC RPC version 2 (RFC 5531)

* §11 record marking: a record is fragments, each a 4-byte header (last-fragment bit,
  31-bit length) and that many data bytes (`encRecord`, `readRecord`,
  `readRecord_encRecord`).
* §8.2 and §9 call header: `opaque_auth` with a body of at most 400 bytes, `rpc_msg` with
  `mtype = CALL` and `call_body` (`decCall`).
* §9 replies: which reply a server sends for a decoded call (`serverReply`) and the
  accepted-reply encoding with an `AUTH_NONE` verifier (`encAccepted`).
* Appendix A `authsys_parms`: `machinename<255>`, `gids<16>` (`decAuthSys`).
-/

namespace EdenNfs.Spec

/-- §11: the highest-order header bit marks the last fragment. -/
def lastBit : Nat := 2147483648

/-! ## Record marking (§11) -/

/-- The record whose fragments carry `init` (not last) and then `last`; each fragment's
data must be shorter than 2^31 bytes (`readRecord_encRecord` assumes it). -/
def encRecord (init : List Bytes) (last : Bytes) : Bytes :=
  init.flatMap (fun d => be32 d.length ++ d) ++ (be32 (lastBit + last.length) ++ last)

/-- Read fragments until one has the last-fragment bit; return their concatenated data
and the rest of the stream. `none` means the stream does not yet hold a whole record.
`fuel` bounds the number of fragments. -/
def readFragments : Nat → Bytes → Option (Bytes × Bytes)
  | 0, _ => none
  | fuel + 1, bs =>
    match rd32 bs with
    | some (h, r) =>
      match split? (h % lastBit) r with
      | some (d, r') =>
        if lastBit ≤ h then some (d, r')
        else
          match readFragments fuel r' with
          | some (d', r'') => some (d ++ d', r'')
          | none => none
      | none => none
    | none => none

/-- Read one record. Each fragment takes at least 4 bytes, so a fuel of the stream length
never runs out first. -/
def readRecord (bs : Bytes) : Option (Bytes × Bytes) := readFragments bs.length bs

theorem readFragments_encRecord (init : List Bytes) (last rest : Bytes)
    (hi : ∀ d ∈ init, d.length < lastBit) (hl : last.length < lastBit) (fuel : Nat)
    (hf : init.length < fuel) :
    readFragments fuel (encRecord init last ++ rest) = some (init.flatten ++ last, rest) := by
  induction init generalizing fuel with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h32 : lastBit + last.length < 2 ^ 32 := by unfold lastBit at *; omega
    have hm : (lastBit + last.length) % lastBit = last.length := by unfold lastBit at *; omega
    have e : encRecord [] last ++ rest = be32 (lastBit + last.length) ++ (last ++ rest) := by
      simp [encRecord]
    rw [e, readFragments, rd32_be32 h32]
    dsimp only
    rw [hm, split?_append]
    dsimp only
    rw [ite_eq_left (Nat.le_add_right _ _)]
    simp
  | cons d ds ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hd := hi d (by simp)
    have h32 : d.length < 2 ^ 32 := by unfold lastBit at hd; omega
    have hih := ih (fun x hx => hi x (by simp [hx])) k (by simp at hf; omega)
    have e : encRecord (d :: ds) last ++ rest = be32 d.length ++ (d ++ (encRecord ds last ++ rest)) := by
      simp [encRecord]
    rw [e, readFragments, rd32_be32 h32]
    dsimp only
    rw [Nat.mod_eq_of_lt hd, split?_append]
    dsimp only
    rw [ite_eq_right (Nat.not_le.mpr hd), hih]
    simp

theorem encRecord_length_ge (init : List Bytes) (last : Bytes) :
    4 * (init.length + 1) ≤ (encRecord init last).length := by
  induction init with
  | nil => simp [encRecord, be32_length]
  | cons d ds ih => simp only [encRecord, List.flatMap_cons, List.length_append,
      List.length_cons, be32_length] at *; omega

/-- §11 round trip: a stream that starts with a record yields its data and the rest. -/
theorem readRecord_encRecord (init : List Bytes) (last rest : Bytes)
    (hi : ∀ d ∈ init, d.length < lastBit) (hl : last.length < lastBit) :
    readRecord (encRecord init last ++ rest) = some (init.flatten ++ last, rest) := by
  apply readFragments_encRecord init last rest hi hl
  have := encRecord_length_ge init last
  simp only [List.length_append]; omega

/-! ## Call header (§8.2, §9) -/

/-- §8.2 `opaque_auth`. -/
structure OpaqueAuth where
  /-- The authentication flavor. -/
  flavor : Nat
  /-- The opaque body. -/
  body : Bytes
  deriving DecidableEq, Repr

/-- §9 the fields of a call message before the procedure parameters. -/
structure Call where
  /-- The transaction identifier. -/
  xid : Nat
  /-- The RPC version. -/
  rpcvers : Nat
  /-- The program number. -/
  prog : Nat
  /-- The program version. -/
  vers : Nat
  /-- The procedure number. -/
  proc : Nat
  /-- The credential. -/
  cred : OpaqueAuth
  /-- The verifier. -/
  verf : OpaqueAuth
  deriving DecidableEq, Repr

/-- §8.2 encoding; an RFC `opaque_auth` has a body of at most 400 bytes. -/
def encOpaqueAuth (a : OpaqueAuth) : Bytes := be32 a.flavor ++ encVar a.body

/-- The flavor numbers RFC 5531 assigns, in §8.2 and in Appendix C's authentication flavor
numbers: `AUTH_NONE` 0 through `RPCSEC_GSS` 6 (RFC 1813's AUTH_UNIX, AUTH_DES and AUTH_KERB
are 1, 3 and 4), `AUTH_NW` 30001, `AUTH_SEC` 200000, `AUTH_ESV` 200004, 300000-300002, the
RPCSEC_GSS pseudo-flavors 390000-390255 and NeXT's 200100000 (the `200000000 Reserved` line
assigns nothing). The enumeration is open
(`/* and more to be defined */`); flavors IANA assigned after RFC 5531 are outside the slice. -/
def authFlavors (f : Nat) : Bool :=
  decide (f ≤ 6) || f == 30001 || f == 200000 || f == 200004 ||
    (decide (300000 ≤ f) && decide (f ≤ 300002)) ||
    (decide (390000 ≤ f) && decide (f ≤ 390255)) || f == 200100000

/-- §8.2: a listed flavor and `opaque body<400>`. -/
def decOpaqueAuth : Dec OpaqueAuth :=
  Dec.bind (decEnum authFlavors) fun flavor => Dec.bind (decVar 400) fun body bs =>
    some (⟨flavor, body⟩, bs)

/-- §9 `rpc_msg` with `mtype = CALL` (0), up to the procedure parameters. -/
def encCall (c : Call) : Bytes :=
  be32 c.xid ++ be32 0 ++ be32 c.rpcvers ++ be32 c.prog ++ be32 c.vers ++ be32 c.proc ++
    encOpaqueAuth c.cred ++ encOpaqueAuth c.verf

/-- Decode a call message; anything but `mtype = CALL` is not a call. -/
def decCall : Dec Call :=
  Dec.bind rd32 fun xid => Dec.bind rd32 fun mtype =>
  if mtype ≠ 0 then fun _ => none else
  Dec.bind rd32 fun rpcvers => Dec.bind rd32 fun prog => Dec.bind rd32 fun vers =>
  Dec.bind rd32 fun proc => Dec.bind decOpaqueAuth fun cred =>
  Dec.bind decOpaqueAuth fun verf bs => some (⟨xid, rpcvers, prog, vers, proc, cred, verf⟩, bs)

/-! ## Replies (§9) -/

/-- §9 `accept_stat` with its arm data. -/
inductive AcceptStat where
  | success
  | progUnavail
  | progMismatch (low high : Nat)
  | procUnavail
  | garbageArgs
  | systemErr
  deriving DecidableEq, Repr

/-- §9 `reply_body`, without the `SUCCESS` results. -/
inductive Reply where
  | accepted (s : AcceptStat)
  | rpcMismatch (low high : Nat)
  | authError (stat : Nat)
  deriving DecidableEq, Repr

/-- A program as a server offers it: number, supported versions `low..high`, and for each
procedure it implements, whether given parameters decode. -/
structure Program where
  /-- The program number. -/
  prog : Nat
  /-- The lowest supported version. -/
  low : Nat
  /-- The highest supported version. -/
  high : Nat
  /-- For each implemented procedure, whether given parameters decode. -/
  argsDecode : Nat → Option (Bytes → Bool)

/-- §9: the reply to a decoded call whose credential the server accepts: `RPC_MISMATCH`
(2, 2) unless `rpcvers = 2`, then `PROG_UNAVAIL`, `PROG_MISMATCH`, `PROC_UNAVAIL`,
`GARBAGE_ARGS` ("procedure can't decode params"), or `SUCCESS`. -/
def serverReply (p : Program) (c : Call) (params : Bytes) : Reply :=
  if c.rpcvers ≠ 2 then .rpcMismatch 2 2
  else if c.prog ≠ p.prog then .accepted .progUnavail
  else if ¬(p.low ≤ c.vers ∧ c.vers ≤ p.high) then .accepted (.progMismatch p.low p.high)
  else
    match p.argsDecode c.proc with
    | none => .accepted .procUnavail
    | some dec => if dec params then .accepted .success else .accepted .garbageArgs

/-- `accept_stat` code and arm data. -/
def encAcceptStat : AcceptStat → Bytes
  | .success => be32 0
  | .progUnavail => be32 1
  | .progMismatch low high => be32 2 ++ be32 low ++ be32 high
  | .procUnavail => be32 3
  | .garbageArgs => be32 4
  | .systemErr => be32 5

/-- §9, §10.1: an accepted reply (`mtype = REPLY`, `MSG_ACCEPTED`) with an `AUTH_NONE`
verifier of length zero, up to the procedure results. -/
def encAccepted (xid : Nat) (s : AcceptStat) : Bytes :=
  be32 xid ++ be32 1 ++ be32 0 ++ encOpaqueAuth ⟨0, []⟩ ++ encAcceptStat s

/-! ## AUTH_SYS (Appendix A) -/

/-- Appendix A `authsys_parms`. -/
structure AuthSys where
  /-- `stamp`. -/
  stamp : Nat
  /-- `machinename`. -/
  machinename : Bytes
  /-- `uid`. -/
  uid : Nat
  /-- `gid`. -/
  gid : Nat
  /-- `gids`. -/
  gids : List Nat
  deriving DecidableEq, Repr

/-- Appendix A: `string machinename<255>`, `unsigned int gids<16>`. -/
def decAuthSys : Dec AuthSys :=
  Dec.bind rd32 fun stamp => Dec.bind (decVar 255) fun name => Dec.bind rd32 fun uid =>
  Dec.bind rd32 fun gid => Dec.bind (decUIntArray 16) fun gids bs =>
  some (⟨stamp, name, uid, gid, gids⟩, bs)

end EdenNfs.Spec
