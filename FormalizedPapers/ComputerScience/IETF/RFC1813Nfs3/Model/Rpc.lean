/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`eden/fs/nfs/rpc/Rpc.h`, `eden/fs/nfs/rpc/Rpc.cpp`, `eden/fs/nfs/rpc/RpcServer.cpp` (https://github.com/meta/sapling, commit c1b9fd568745556196c3dcafb9802749ae95c42a):
Copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the GNU General Public License version 2 (https://www.gnu.org/licenses/old-licenses/gpl-2.0.html).
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Model.Xdr

/-!
# EdenFS ONC RPC server (`eden/fs/nfs/rpc/Rpc.{h,cpp}`, `RpcServer.cpp`)

* Record marking: `RpcConnectionHandler::readOneRequest` scans fragment headers in the
  read buffer and splits off a whole record; `coalesceFragments` rebuilds a
  multi-fragment record as one fragment; the worker trims the 4-byte header
  (`readRequest`).
* `peekRpcCallHeader`, the fast path of `tryConsumeReadBuffer`, the call-header decode of
  `dispatchAndReply`, `serializeReply`, `parseAuthSysCreds`.
* The reply decision of `dispatchAndReply` with `Nfsd3ServerProcessor::dispatchRpc`
  (`nfsd3Reply`) and `MountdServerProcessor::dispatchRpc` (`mountdReply`).

Abstracted: sockets, threads, futures and the rate limiter (the JUKEBOX backpressure
reply); `checkAuthentication` is an input (`auth`, 0 = `AUTH_OK`), since its uid/gid
access policy is configuration, not RFC 5531.
-/

namespace EdenNfs.Model

/-- `fragmentHeader & 0x7fffffff`. -/
def fragLen (h : Nat) : Nat := h &&& 2147483647

/-- `(fragmentHeader & 0x80000000) != 0`. -/
def isLast (h : Nat) : Bool := h &&& 2147483648 != 0

theorem testBit_2147483647 (i : Nat) : (2147483647 : Nat).testBit i = decide (i < 31) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 31
  · have : ∀ j, j < 31 → 2147483647 / 2 ^ j % 2 = 1 := by decide
    simp [this i hi, hi]
  · have h2 : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2147483647 / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (by simp only [Nat.reducePow] at h2; omega)
    simp [this, hi]

theorem fragLen_eq (h : Nat) : fragLen h = h % 2147483648 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e2 : (2147483648 : Nat) = 2 ^ 31 := by decide
  rw [fragLen, Nat.testBit_and, testBit_2147483647, e2, Nat.testBit_mod_two_pow]
  cases h.testBit i <;> cases decide (i < 31) <;> rfl

theorem testBit_2147483648 (i : Nat) : (2147483648 : Nat).testBit i = decide (31 = i) := by
  have := @Nat.testBit_two_pow 31 i
  simpa using this

theorem and_2147483648 (h : Nat) :
    h &&& 2147483648 = if h.testBit 31 then 2147483648 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_2147483648 i]
  cases hb : h.testBit 31
  · rw [ite_eq_right (by simp), Nat.zero_testBit]
    cases hi : decide (31 = i)
    · simp
    · simp at hi; subst hi; simp [hb]
  · rw [ite_eq_left rfl, testBit_2147483648 i]
    cases hi : decide (31 = i)
    · simp
    · simp at hi; subst hi; simp [hb]

/-- For a 32-bit header, the last-fragment test is `h ≥ 2^31`. -/
theorem isLast_iff (h : Nat) (hh : h < 2 ^ 32) : isLast h = true ↔ 2147483648 ≤ h := by
  have t31 : h.testBit 31 = decide (h / 2 ^ 31 % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [isLast, and_2147483648]
  cases hb : h.testBit 31
  · rw [ite_eq_right (by simp)]; rw [hb] at t31
    have : ¬ (h / 2 ^ 31 % 2 = 1) := by intro c; simp [c] at t31
    constructor
    · intro c; exact absurd c (by decide)
    · intro c; exact absurd (by omega) this
  · rw [ite_eq_left rfl]; rw [hb] at t31
    have : h / 2 ^ 31 % 2 = 1 := of_decide_eq_true t31.symm
    constructor
    · intro _; omega
    · intro _; decide

/-! ## Record marking -/

/-- The loop of `readOneRequest`: read a header (`tryReadBE`), give up unless `len` more
bytes are there (`canAdvance`), skip them, stop after the last fragment. Returns the
bytes the record spans and its fragment count; `none` is "try again later". The C++ loop
is unbounded; `fuel` bounds the fragment count. -/
def scan : Nat → Bytes → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    match rd32 bs with
    | some (h, r) =>
      if fragLen h ≤ r.length then
        if isLast h then some (4 + fragLen h, 1)
        else
          match scan fuel (r.drop (fragLen h)) with
          | some (n, c) => some (4 + fragLen h + n, c + 1)
          | none => none
      else none
    | none => none

/-- The data `coalesceFragments` appends after its placeholder header: each fragment's
`split(len)` (skipped when `len` is 0), until the last fragment. Faithful on records `scan`
accepts, the only ones `readRequest` passes: on a short fragment C++ `split` throws, while
this truncates. -/
def coalesce : Nat → Bytes → Bytes
  | 0, _ => []
  | fuel + 1, bs =>
    match rd32 bs with
    | some (h, r) =>
      r.take (fragLen h) ++ (if isLast h then [] else coalesce fuel (r.drop (fragLen h)))
    | none => []

/-- `readOneRequest` (`readBuf_.split(c.getCurrentPosition())`) followed by the worker's
trim of the 4-byte header: a single-fragment record loses its own header, a longer one is
coalesced first. Returns the call message and the rest of the buffer. -/
def readRequest (buf : Bytes) : Option (Bytes × Bytes) :=
  match scan buf.length buf with
  | some (n, count) =>
    let record := buf.take n
    some (if count = 1 then record.drop 4 else coalesce record.length record, buf.drop n)
  | none => none

/-! ## Call header -/

/-- `XdrTrait<opaque_auth>::deserialize`: the flavor as an unchecked enum, the body as a
byte vector (no 400-byte limit). -/
def deserializeOpaqueAuth : Dec (Nat × Bytes) :=
  Dec.bind rd32 fun flavor => Dec.bind deserializeBytes fun body bs => some ((flavor, body), bs)

/-- The fields `dispatchAndReply` reads from `rpc_msg_call`. -/
structure CallMsg where
  /-- `xid`. -/
  xid : Nat
  /-- `mtype`. -/
  mtype : Nat
  /-- `rpcvers`. -/
  rpcvers : Nat
  /-- `prog`. -/
  prog : Nat
  /-- `vers`. -/
  vers : Nat
  /-- `proc`. -/
  proc : Nat
  /-- The credential: flavor and body. -/
  cred : Nat × Bytes
  /-- The verifier: flavor and body. -/
  verf : Nat × Bytes
  deriving DecidableEq, Repr

/-- `XdrTrait<rpc_msg_call>::deserialize`; `mtype` is an unchecked enum. -/
def deserializeCall : Dec CallMsg :=
  Dec.bind rd32 fun xid => Dec.bind rd32 fun mtype => Dec.bind rd32 fun rpcvers =>
  Dec.bind rd32 fun prog => Dec.bind rd32 fun vers => Dec.bind rd32 fun proc =>
  Dec.bind deserializeOpaqueAuth fun cred => Dec.bind deserializeOpaqueAuth fun verf bs =>
  some (⟨xid, mtype, rpcvers, prog, vers, proc, cred, verf⟩, bs)

/-- `peekRpcCallHeader` on a record that still has its fragment header: at least 28 bytes,
`msg_type` CALL and `rpcvers` 2; returns `(xid, proc)`. Program and version are skipped. -/
def peekRpcCallHeader (record : Bytes) : Option (Nat × Nat) :=
  if record.length < 28 then none
  else
    match rd32 (record.drop 4) with
    | some (xid, r1) =>
      match rd32 r1 with
      | some (mtype, r2) =>
        match rd32 r2 with
        | some (rpcvers, r3) =>
          match rd32 (r3.drop 8) with
          | some (proc, _) => if mtype = 0 ∧ rpcvers = 2 then some (xid, proc) else none
          | none => none
        | none => none
      | none => none
    | none => none

/-- `serializeReply`: `rpc_msg_reply{xid, REPLY, MSG_ACCEPTED, {AUTH_NONE, {}}, stat}`. -/
def serializeReply (xid stat : Nat) : Bytes :=
  be32 xid ++ be32 1 ++ be32 0 ++ be32 0 ++ serializeVariable [] ++ be32 stat

/-! ## Replies -/

/-- What the server writes for one call: an accepted reply with its `accept_stat` and,
for `PROG_MISMATCH`, the `mismatch_info` written after it; `MSG_DENIED`; or nothing, when
an exception escapes `dispatchAndReply` (`writeReply` logs it and returns). -/
inductive Outcome where
  | accepted (stat : Nat) (mismatch : Option (Nat × Nat))
  | rpcMismatch (low high : Nat)
  | authError (stat : Nat)
  | noReply
  deriving DecidableEq, Repr

/-- The exceptions an argument decoder raises: `std::out_of_range` (cursor underflow,
`checkLength`) or `std::underflow_error` (`IOBufQueue::split`), and `RpcParsingError`. -/
inductive Err where
  | outOfRange
  | parsing
  deriving DecidableEq, Repr

/-- `dispatchAndReply` with `Nfsd3ServerProcessor::dispatchRpc` on a call message `msg`.
`auth` stands for `checkAuthentication`'s result on this call, which the call, its
credential, the exempt procedures and the configuration determine. The witnesses use
`AUTH_OK` (0), the result with no access policy configured; under a policy that rejects the
call, the slow path answers `authError` instead, while the fast path skips the check.
`args proc params` is what `peekInodeNumber`
and the procedure handler raise while decoding and, for WRITE, splitting off the data
(`EdenNfs.Model.Nfs3.args`). An
`RpcParsingError` becomes `GARBAGE_ARGS`, any other exception `SYSTEM_ERR`. -/
def nfsd3Reply (auth : Nat) (args : Nat → Bytes → Except Err Unit) (msg : Bytes) : Outcome :=
  match deserializeCall msg with
  | none => .noReply
  | some (c, params) =>
    if c.rpcvers ≠ 2 then .rpcMismatch 2 2
    else if auth ≠ 0 then .authError auth
    else if c.prog ≠ 100003 then .accepted 1 none
    else if c.vers ≠ 3 then .accepted 2 (some (3, 3))
    else if 22 ≤ c.proc then .accepted 3 none
    else
      match args c.proc params with
      | .error .parsing => .accepted 4 none
      | .error .outOfRange => .accepted 5 none
      | .ok () => if c.proc = 21 then .accepted 3 none else .accepted 0 none

/-- `tryConsumeReadBuffer` for nfsd3 on one record (fragment header included): with
`nfs:fast-path-rpcs` on and a peekable header, NULL gets `SUCCESS` and COMMIT or an
out-of-table procedure gets `PROC_UNAVAIL` on the EventBase thread; everything else goes
to `nfsd3Reply` on the payload (assuming no JUKEBOX backpressure: the rate limiter's inline
reply is abstracted). -/
def nfsd3Request (fastPath : Bool) (auth : Nat) (args : Nat → Bytes → Except Err Unit)
    (record : Bytes) : Outcome :=
  let slow := nfsd3Reply auth args (record.drop 4)
  if fastPath then
    match peekRpcCallHeader record with
    | some (_, proc) =>
      if proc = 0 then .accepted 0 none
      else if proc = 21 ∨ 22 ≤ proc then .accepted 3 none
      else slow
    | none => slow
  else slow

/-- `dispatchAndReply` with `MountdServerProcessor::dispatchRpc` (authentication is the
base class's: always `AUTH_OK`). MNT decodes its `dirpath` with `XdrTrait<std::string>`
(`canonicalPath` and the mount table are not modeled);
DUMP, UMNT and UMNTALL reply `PROC_UNAVAIL`; NULL and EXPORT succeed. -/
def mountdReply (msg : Bytes) : Outcome :=
  match deserializeCall msg with
  | none => .noReply
  | some (c, params) =>
    if c.rpcvers ≠ 2 then .rpcMismatch 2 2
    else if c.prog ≠ 100005 then .accepted 1 none
    else if c.vers ≠ 3 then .accepted 2 (some (3, 3))
    else if 6 ≤ c.proc then .accepted 3 none
    else if c.proc = 1 then
      match deserializeBytes params with
      | some _ => .accepted 0 none
      | none => .accepted 5 none
    else if c.proc = 2 ∨ c.proc = 3 ∨ c.proc = 4 then .accepted 3 none
    else .accepted 0 none

/-! ## AUTH_SYS -/

/-- The body parse of `parseAuthSysCreds`: `machinename` of at most 255 bytes and at most
16 `gids`; any failure yields `none`. The caller ignores the trailing bytes. -/
def parseAuthSys : Dec (Nat × Bytes × Nat × Nat × List Nat) :=
  Dec.bind rd32 fun stamp => Dec.bind rd32 fun nameLen =>
  if 255 < nameLen then fun _ => none else
  Dec.bind (fun bs => split? nameLen bs) fun name =>
  Dec.bind (fun bs => (skip (if nameLen % 4 = 0 then 0 else 4 - nameLen % 4) bs).map ((), ·))
    fun _ =>
  Dec.bind rd32 fun uid => Dec.bind rd32 fun gid => Dec.bind rd32 fun gidsLen =>
  if 16 < gidsLen then fun _ => none else
  Dec.bind (deserializeUInts gidsLen) fun gids bs => some ((stamp, name, uid, gid, gids), bs)

/-- `parseAuthSysCreds`: a credential whose flavor is not AUTH_SYS (1) carries no
identity; otherwise the body is parsed. -/
def parseAuthSysCreds (flavor : Nat) (body : Bytes) : Option (Nat × Bytes × Nat × Nat × List Nat) :=
  if flavor ≠ 1 then none else (parseAuthSys body).map Prod.fst

end EdenNfs.Model
