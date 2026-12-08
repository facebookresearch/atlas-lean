/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8445Ice.Spec.Priority
import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Spec.Integrity
import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Spec.Address

/-!
# RFC 8445 §7: connectivity checks

The STUN layer (header, attribute walk, MESSAGE-INTEGRITY, FINGERPRINT, ERROR-CODE) is the
RFC 8489 specification of `FormalizedPapers.ComputerScience.IETF.RFC8489Stun` (namespace
`Stun`). This module adds what ICE requires of a
Binding check on top of it:

- §7.1 and §7.2.2: what a check request carries (USERNAME `RFRAG:LFRAG`, PRIORITY,
  ICE-CONTROLLING or ICE-CONTROLLED, USE-CANDIDATE only from the controlling agent,
  MESSAGE-INTEGRITY with the peer's password, FINGERPRINT);
- §7.3 with RFC 8489 §6.3 and §9.1.3: how the receiving agent decides a request: discard,
  an error response, or a success response with its role after §7.3.1.1 repair;
- §7.2.5 with RFC 8489 §9.1.4: how the sending agent decides a response.

Only the SHA-1 MESSAGE-INTEGRITY is in scope; MESSAGE-INTEGRITY-SHA256 is not modeled.
HMAC-SHA1 is the parameter `mac` throughout.
-/

namespace Ice

open Stun

/-! ## Constants (RFC 8489 §18.2-18.3, RFC 8445 §16.1) -/

/-- RFC 8489 §18.2: Binding request. -/
def msgBindingRequest : Nat := 0x0001
/-- RFC 8489 §18.2: Binding success response. -/
def msgBindingSuccess : Nat := 0x0101
/-- RFC 8489 §18.2: Binding error response. -/
def msgBindingError : Nat := 0x0111

/-- RFC 8489 §18.3: USERNAME. -/
def attrUsername : Nat := 0x0006
/-- RFC 8489 §18.3: MESSAGE-INTEGRITY. -/
def attrMessageIntegrity : Nat := 0x0008
/-- RFC 8489 §18.3: ERROR-CODE. -/
def attrErrorCode : Nat := 0x0009
/-- RFC 8489 §18.3: XOR-MAPPED-ADDRESS. -/
def attrXorMappedAddress : Nat := 0x0020
/-- RFC 8445 §16.1: PRIORITY. -/
def attrPriority : Nat := 0x0024
/-- RFC 8445 §16.1: USE-CANDIDATE. -/
def attrUseCandidate : Nat := 0x0025
/-- RFC 8489 §18.3: FINGERPRINT. -/
def attrFingerprint : Nat := 0x8028
/-- RFC 8445 §16.1: ICE-CONTROLLED. -/
def attrIceControlled : Nat := 0x8029
/-- RFC 8445 §16.1: ICE-CONTROLLING. -/
def attrIceControlling : Nat := 0x802A

/-- Eight octets, big-endian (the 64-bit tiebreaker of §7.1.3). -/
def enc64 (v : Nat) : Bytes := enc32 (v / 4294967296) ++ enc32 v

/-! ## Credentials (§5.3, §7.2.2, §7.3) -/

/-- What one agent knows during a session: its own and the peer's username fragment and
password (§5.3), its role (§6.1.1) and its 64-bit tiebreaker (§7.1.3). -/
structure Agent where
  /-- The agent's own username fragment. -/
  localUfrag : Bytes
  /-- The agent's own password. -/
  localPwd : Bytes
  /-- The peer's username fragment. -/
  remoteUfrag : Bytes
  /-- The peer's password. -/
  remotePwd : Bytes
  /-- The agent's current role. -/
  role : Role
  /-- The agent's 64-bit tiebreaker. -/
  tiebreaker : Nat
deriving DecidableEq, Repr

/-- The ASCII colon that separates the two fragments of USERNAME. -/
def colon : UInt8 := 58

/-- §7.2.2: a check from this agent carries USERNAME `RFRAG:LFRAG`, the peer's fragment
first. -/
def requestUsername (a : Agent) : Bytes := a.remoteUfrag ++ colon :: a.localUfrag

/-- §7.3: "The agent MUST consider the username to be valid if it consists of two values
separated by a colon, where the first value is equal to the username fragment generated
by the agent". Fragments are non-empty ice-chars, which exclude the colon (an empty fragment
or one with a colon is never matched), so the first value is the text before the first
colon. -/
def usernameValid (localUfrag u : Bytes) : Bool :=
  !localUfrag.isEmpty && localUfrag.all (fun b => decide (b ≠ colon)) &&
  decide (u.take localUfrag.length = localUfrag) &&
    match u.drop localUfrag.length with
    | c :: rest => decide (c = colon) && !rest.isEmpty && rest.all (fun b => decide (b ≠ colon))
    | [] => false

/-! ## What a check says (§7.1) -/

/-- The first attribute of a type. -/
def firstOf (t : Nat) (as : List Attr) : Option Attr :=
  as.find? (fun a => decide (a.type = t))

/-- The value of a fixed-size integer attribute; `none` for a wrong size, which
`CheckView.malformed` records. -/
def uintOf (size : Nat) (a : Attr) : Option Nat :=
  if a.value.length = size then some (be a.value) else none

/-- The ICE attributes of a check, read from the attributes an agent processes (RFC 8489
§9: none after MESSAGE-INTEGRITY except FINGERPRINT). -/
structure CheckView where
  /-- The PRIORITY value, if present with 4 octets. -/
  priority : Option Nat
  /-- Whether an empty USE-CANDIDATE is present. -/
  useCandidate : Bool
  /-- The ICE-CONTROLLING tiebreaker, if present with 8 octets. -/
  controlling : Option Nat
  /-- The ICE-CONTROLLED tiebreaker, if present with 8 octets. -/
  controlled : Option Nat
  /-- Whether one of these attributes is present but malformed (§16.1): a PRIORITY that is not
  4 octets, a USE-CANDIDATE with content, or an ICE-CONTROLLING or ICE-CONTROLLED that is not
  8 octets. -/
  malformed : Bool
deriving DecidableEq, Repr

/-- Read the ICE attributes of a check from the attributes an agent processes. -/
def viewOf (as : List Attr) : CheckView :=
  { priority := (firstOf attrPriority as).bind (uintOf 4)
    useCandidate := ((firstOf attrUseCandidate as).filter (·.value.isEmpty)).isSome
    controlling := (firstOf attrIceControlling as).bind (uintOf 8)
    controlled := (firstOf attrIceControlled as).bind (uintOf 8)
    malformed :=
      (firstOf attrPriority as).any (fun a => a.value.length != 4) ||
      (firstOf attrUseCandidate as).any (fun a => !a.value.isEmpty) ||
      (firstOf attrIceControlling as).any (fun a => a.value.length != 8) ||
      (firstOf attrIceControlled as).any (fun a => a.value.length != 8) }

/-! ## Server procedure (§7.3) -/

/-- §7.3.1.1 for an agent in `role` with tiebreaker `tb`: `some r` keeps or switches the
role to `r`; `none` is the 487 (Role Conflict) error response. -/
def resolveRole (role : Role) (tb : Nat) (v : CheckView) : Option Role :=
  match role, v.controlling, v.controlled with
  | .controlling, some t, _ => if tb ≥ t then none else some .controlled
  | .controlled, _, some t => if tb ≥ t then some .controlling else none
  | r, _, _ => some r

/-- How the receiving agent answers a datagram (§7.3). -/
inductive ServerOutcome where
  /-- RFC 8489 §6.3: silently discarded. -/
  | discard
  /-- An error response with this code. -/
  | error (code : Nat)
  /-- A success response; the agent's role after §7.3.1.1, the peer-reflexive priority
  (§7.3.1.3) and whether the controlled agent records a nomination (§7.3.1.5). -/
  | success (role : Role) (priority : Nat) (nominate : Bool)
deriving DecidableEq, Repr

/-- How an agent answers a received datagram that should be a Binding request:
- RFC 8489 §6.3: the header rules of §5, the method and class, and FINGERPRINT (ICE "MUST
  utilize the FINGERPRINT mechanism", §7.3); any failure discards;
- RFC 8489 §9.1.3: no MESSAGE-INTEGRITY or no USERNAME gives 400; an invalid username
  (§7.3) or a wrong HMAC with the agent's own password gives 401;
- §7.1.1: PRIORITY "MUST be included"; a request without it gets 400, and so does a request
  carrying a malformed PRIORITY, USE-CANDIDATE, ICE-CONTROLLING or ICE-CONTROLLED (§16.1 fixes
  their sizes; RFC 8489 §14.8 defines 400 for a malformed request);
- §7.1.3: a check carries ICE-CONTROLLING (controlling agent) or ICE-CONTROLLED (controlled
  agent); a request with neither, or with both, gets 400 (policy: §7.3.1.1 assumes exactly one
  and names no response for the other cases);
- §7.3.1.1: role conflict repair, then the success response. -/
def serverCheck (mac : Bytes → Bytes → Bytes) (a : Agent) (dgram : Bytes) : ServerOutcome :=
  match parseMessage dgram with
  | none => .discard
  | some (h, as) =>
    if h.msgType ≠ msgBindingRequest then .discard
    else if !fingerprintValid dgram as then .discard
    else
      let ps := processedAttrs as
      match firstOf attrUsername ps, findAttr attrMessageIntegrity 20 as with
      | some u, some _ =>
        if !usernameValid a.localUfrag u.value then .error 401
        else if !miValid mac a.localPwd dgram as then .error 401
        else
          let v := viewOf ps
          if v.malformed then .error 400 else
          if v.controlling.isSome == v.controlled.isSome then .error 400 else
          match v.priority with
          | none => .error 400
          | some p =>
            match resolveRole a.role a.tiebreaker v with
            | none => .error 487
            | some r => .success r p (decide (r = .controlled) && v.useCandidate)
      | _, _ => .error 400

/-! ## Remote candidates and their identifiers (§7.3.1.3) -/

/-- What an agent knows of a remote candidate: its transport address, component ID and priority
(§5.1.2). -/
structure RemoteCand where
  /-- The transport address. -/
  addr : TransportAddress
  /-- The component ID. -/
  component : Nat
  /-- The priority. -/
  priority : Nat
deriving DecidableEq, Repr

/-- §7.3.1.3 for a request from `src` received on a local candidate of component `comp` with
PRIORITY `prio`. The agent's remote candidates form a list that only grows: the candidates the
peer signaled, then each peer-reflexive candidate the agent learns, appended ("This candidate is
added to the list of remote candidates"). A remote candidate's identifier (`SentCheck.dstId`) is
its position in this list; an identifier never changes once assigned and names one candidate,
also when candidates share a transport address. "If the source transport address of the request
does not match any existing remote candidates, it represents a new peer-reflexive remote
candidate", whose priority is `prio` and whose component is `comp`. Returns the list after the
request and the identifier of the remote candidate of the §7.3.1.4 pair. Policy: only candidates
of the component match (candidate pairs never cross components), and when several share `src`
the first in the list is taken. -/
def learnRemote (rs : List RemoteCand) (src : TransportAddress) (comp prio : Nat) :
    List RemoteCand × Nat :=
  match rs.findIdx? (fun r => decide (r.addr = src ∧ r.component = comp)) with
  | some i => (rs, i)
  | none => (rs ++ [⟨src, comp, prio⟩], rs.length)

/-- Learning never changes the candidate an existing identifier names. -/
theorem learnRemote_stable (rs : List RemoteCand) (src : TransportAddress) (comp prio j : Nat)
    (hj : j < rs.length) : (learnRemote rs src comp prio).1[j]? = rs[j]? := by
  unfold learnRemote
  split
  · rfl
  · exact List.getElem?_append_left hj

/-- The identifier `learnRemote` returns names a remote candidate of the request's component at
the request's source transport address. -/
theorem learnRemote_id (rs : List RemoteCand) (src : TransportAddress) (comp prio : Nat) :
    ∃ r, (learnRemote rs src comp prio).1[(learnRemote rs src comp prio).2]? = some r ∧
      r.addr = src ∧ r.component = comp := by
  unfold learnRemote
  split
  · rename_i i hi
    obtain ⟨h, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    exact ⟨rs[i], List.getElem?_eq_getElem h, by simpa using hp⟩
  · exact ⟨⟨src, comp, prio⟩, by simp, rfl, rfl⟩

/-- A source matching no remote candidate of the component is a new peer-reflexive candidate,
appended with the request's PRIORITY and the component; its identifier is the old length. -/
theorem learnRemote_new (rs : List RemoteCand) (src : TransportAddress) (comp prio : Nat)
    (h : ∀ r ∈ rs, ¬(r.addr = src ∧ r.component = comp)) :
    learnRemote rs src comp prio = (rs ++ [⟨src, comp, prio⟩], rs.length) := by
  unfold learnRemote
  rw [List.findIdx?_eq_none_iff.mpr (fun r hr => by simpa using h r hr)]

/-! ## Client procedure (§7.1, §7.2) -/

/-- §7.1 and §7.2.2: the request an agent sends when it checks a pair, nominating or
not. `prio` is the priority the agent's own §5.1.2 formula gives the local candidate with
the peer-reflexive type preference (§7.1.1; `prflxPriority` under the recommended
formula): PRIORITY must carry exactly that value, and the value must be in the §5.1.2
range. Also: a Binding request with USERNAME `RFRAG:LFRAG`, the role attribute with the
agent's 64-bit tiebreaker and not the other one, none of the four ICE attributes malformed,
USE-CANDIDATE exactly when a controlling
agent nominates, MESSAGE-INTEGRITY with the peer's password, and FINGERPRINT (§7.2.4). -/
def requestOk (mac : Bytes → Bytes → Bytes) (a : Agent) (prio : Nat) (nominate : Bool)
    (dgram : Bytes) : Bool :=
  match parseMessage dgram with
  | none => false
  | some (h, as) =>
    let ps := processedAttrs as
    let v := viewOf ps
    decide (h.msgType = msgBindingRequest) && fingerprintValid dgram as && !v.malformed &&
      miValid mac a.remotePwd dgram as &&
      decide ((firstOf attrUsername ps).map (·.value) = some (requestUsername a)) &&
      decide (v.priority = some prio) && priorityOk prio &&
      decide (a.tiebreaker < 18446744073709551616) &&
      (match a.role with
        | .controlling => decide (v.controlling = some a.tiebreaker) && v.controlled.isNone
        | .controlled => decide (v.controlled = some a.tiebreaker) && v.controlling.isNone) &&
      decide (v.useCandidate = (decide (a.role = .controlling) && nominate))

/-- The XOR-MAPPED-ADDRESS a message carries, decoded with its transaction ID, from the
attributes an agent processes. -/
def mappedAddressOf (tid : Bytes) (as : List Attr) : Option TransportAddress :=
  (firstOf attrXorMappedAddress (processedAttrs as)).bind (fun x => decodeXorAddress tid x.value)

/-- RFC 8489 §9.1.3 and RFC 8445 §7.3: the success response an agent sends to a check it
accepted from `reqSrc`: a Binding success response with the request's transaction ID,
XOR-MAPPED-ADDRESS carrying the request's source transport address `reqSrc` (§7.3.1.2),
MESSAGE-INTEGRITY computed with the agent's own password (the one that authenticated the
request), no USERNAME, and FINGERPRINT. -/
def responseOk (mac : Bytes → Bytes → Bytes) (a : Agent) (tid : Bytes) (reqSrc : TransportAddress)
    (dgram : Bytes) : Bool :=
  match parseMessage dgram with
  | none => false
  | some (h, as) =>
    decide (h.msgType = msgBindingSuccess) && decide (h.tid = tid) &&
      fingerprintValid dgram as && miValid mac a.localPwd dgram as &&
      decide (mappedAddressOf tid as = some reqSrc) &&
      (firstOf attrUsername as).isNone

/-- A check in flight: its transaction ID, the password its MESSAGE-INTEGRITY used (the
peer's when it was sent), the role and USE-CANDIDATE it carried, whether a controlled agent
sent it as the triggered check of a nominating request (§7.3.1.5), and the transport
addresses it used (`src` local base, `dst` remote candidate) with the remote candidate's
identifier (`dstId`, from `learnRemote`: two remote candidates can share a transport address). -/
structure SentCheck where
  /-- The transaction ID. -/
  tid : Bytes
  /-- The password the request's MESSAGE-INTEGRITY used. -/
  pwd : Bytes
  /-- The role the request announced. -/
  role : Role
  /-- Whether the request carried USE-CANDIDATE. -/
  useCandidate : Bool
  /-- Whether a controlled agent sent it as the triggered check of a nominating request. -/
  triggeredByNomination : Bool
  /-- The local base address it was sent from. -/
  src : TransportAddress
  /-- The remote candidate address it was sent to. -/
  dst : TransportAddress
  /-- The identifier of the remote candidate it was sent to: its position in the agent's list of
  remote candidates, which holds the signaled candidates and, appended as §7.3.1.3 learns them,
  peer-reflexive ones (`learnRemote`). A triggered check to a newly learned peer-reflexive
  candidate (§7.3.1.4) therefore has one too; it keeps remote candidates that share a transport
  address apart. -/
  dstId : Nat
deriving DecidableEq, Repr

/-- How the sending agent treats a response (§7.2.5). -/
inductive ClientOutcome where
  /-- Silently discarded. -/
  | discard
  /-- §7.2.5.1: switch to this role and retry the pair as a triggered check. -/
  | roleSwitch (role : Role)
  /-- §7.2.5.2: the pair fails. -/
  | failed
  /-- §7.2.5.3: the check succeeds. `mapped` is the response's XOR-MAPPED-ADDRESS, the local
  candidate of the valid pair (§7.2.5.3.1-7.2.5.3.2, `validPairOf`); §7.2.5.3.4 says whether
  that valid pair is nominated. -/
  | succeeded (mapped : TransportAddress) (nominated : Bool)
deriving DecidableEq, Repr

/-- §7.2.5 for a datagram received from `from` on `to`, correlated with `sent`:
- RFC 8489 §6.3 and §9.1.4: a response that fails the header or FINGERPRINT checks, carries
  another transaction ID, or is not authenticated with the password the request used
  (`sent.pwd`, RFC 8445 §7.2.2) is discarded;
- §7.2.5.1: 487 switches the role the request announced;
- §7.2.5.2.4: any other error fails the pair (recoverable codes are not distinguished);
- §7.2.5.2.1 and §7.2.5.3: a success response succeeds only if the addresses are symmetric,
  and it reports the XOR-MAPPED-ADDRESS (§7.2.5.3.1); a success response without a decodable
  XOR-MAPPED-ADDRESS fails the pair (an interpretation: the agent cannot construct a valid
  pair).
-/
def clientResponse (mac : Bytes → Bytes → Bytes) (sent : SentCheck)
    (dgram : Bytes) (src dst : TransportAddress) : ClientOutcome :=
  match parseMessage dgram with
  | none => .discard
  | some (h, as) =>
    if h.tid ≠ sent.tid then .discard
    else if !fingerprintValid dgram as then .discard
    else if !miValid mac sent.pwd dgram as then .discard
    else if h.msgType = msgBindingError then
      match (firstOf attrErrorCode (processedAttrs as)).bind (fun e => decodeErrorCode e.value) with
      | some (487, _) => .roleSwitch sent.role.flip
      | _ => .failed
    else if h.msgType = msgBindingSuccess then
      if src = sent.dst ∧ dst = sent.src then
        match mappedAddressOf h.tid as with
        | none => .failed
        | some m =>
          .succeeded m (match sent.role with
            | .controlling => sent.useCandidate
            | .controlled => sent.triggeredByNomination)
      else .failed
    else .discard

/-- §7.2.5.3.2: the valid pair a successful check constructs: its local candidate is the
mapped address (an existing local candidate, or the peer-reflexive one §7.2.5.3.1 discovers),
its remote candidate the destination of the request. The result is the local candidate's
transport address, its base (the request's source), and the remote candidate's transport address
and identifier. It need not be the pair that was checked, nor be on any checklist. -/
def validPairOf (sent : SentCheck) (mapped : TransportAddress) :
    TransportAddress × TransportAddress × TransportAddress × Nat :=
  (mapped, sent.src, sent.dst, sent.dstId)

/-! ## Role conflict theorems -/

/-- The role an agent holds after answering a request: a 487 keeps it. -/
def roleAfter (role : Role) (tb : Nat) (v : CheckView) : Role := (resolveRole role tb v).getD role

/-- A check view carrying only the role attribute of a peer in `role` with tiebreaker `t`. -/
def roleView : Role → Nat → CheckView
  | .controlling, t => ⟨none, false, some t, none, false⟩
  | .controlled, t => ⟨none, false, none, some t, false⟩

/-- §7.3.1.1 repairs a conflict: when two agents in the same role, with distinct
tiebreakers, each answer the other's check, they end in different roles. -/
theorem roleAfter_repairs (r : Role) (tbA tbB : Nat) (h : tbA ≠ tbB) :
    roleAfter r tbA (roleView r tbB) ≠ roleAfter r tbB (roleView r tbA) := by
  cases r <;> rcases Nat.lt_or_ge tbA tbB with h1 | h1 <;>
    simp only [roleAfter, roleView, resolveRole]
  · rw [ite_eq_right (c := tbA ≥ tbB) (by omega), ite_eq_left (c := tbB ≥ tbA) (by omega)]
    exact nofun
  · rw [ite_eq_left (c := tbA ≥ tbB) h1, ite_eq_right (c := tbB ≥ tbA) (by omega)]
    exact nofun
  · rw [ite_eq_right (c := tbA ≥ tbB) (by omega), ite_eq_left (c := tbB ≥ tbA) (by omega)]
    exact nofun
  · rw [ite_eq_left (c := tbA ≥ tbB) h1, ite_eq_right (c := tbB ≥ tbA) (by omega)]
    exact nofun

/-- No conflict, no change: an agent whose peer announces the other role keeps its own. -/
theorem resolveRole_no_conflict (r : Role) (tb t : Nat) :
    resolveRole r tb (roleView r.flip t) = some r := by
  cases r <;> rfl

end Ice
