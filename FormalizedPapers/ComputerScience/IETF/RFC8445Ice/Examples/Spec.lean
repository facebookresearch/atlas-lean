/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8445Ice.Examples.Fixtures

/-!
# Specification examples

Priorities from RFC 8445 §5.1.2.1 with the §5.1.2.2 type preferences, and the §7 decisions
on concrete checks. `toyMac` stands in for HMAC-SHA1.
-/

namespace IceTest

open Stun Ice

/-! ## Priorities -/

-- Host candidate, local preference 65535, component 1: the classic 2130706431.
example : candPriority typePrefHost 65535 1 = 2130706431 := by decide +kernel
-- A browser's host and server-reflexive candidates (local preference 32542, component 1).
example : candPriority typePrefHost 32542 1 = 2122260223 := by decide +kernel
example : candPriority typePrefSrflx 32542 1 = 1686052607 := by decide +kernel
-- The PRIORITY a browser's checks from that host candidate carry (§7.1.1).
example : prflxPriority 32542 1 = 1853824767 := by decide +kernel
example : priorityOk (prflxPriority 32542 1) = true := by decide +kernel
example : priorityOk 0 = false := by decide +kernel
example : priorityOk 2147483648 = false := by decide +kernel
-- Type 0, local preference 0, component 256 gives 0, which §5.1.2 excludes.
example : candPriority 0 0 256 = 0 := by decide +kernel

-- Pair priority: G controlling, D controlled; the tie bit breaks G > D.
example : pairPriority 2130706431 1694498815 = 7277816997797167103 := by decide +kernel
example : pairPriority 1694498815 2130706431 = 7277816997797167102 := by decide +kernel
example : pairPriorityAs .controlling 5 7 = pairPriorityAs .controlled 7 5 := by decide +kernel

/-! ## USERNAME (§7.2.2, §7.3) -/

example : requestUsername (browser .controlled) = ascii "nat1:brw1" := by decide +kernel
example : usernameValid (ascii "nat1") (ascii "nat1:brw1") = true := by decide +kernel
example : usernameValid (ascii "nat1") (ascii "nat1x:brw1") = false := by decide +kernel
example : usernameValid (ascii "nat1") (ascii "nat1:") = false := by decide +kernel
example : usernameValid (ascii "nat1") (ascii "brw1:nat1") = false := by decide +kernel
example : usernameValid (ascii "nat1") (ascii "nat1:a:b") = false := by decide +kernel

/-! ## Receiving a check (§7.3) -/

/-- The browser, controlling, nominates: USERNAME `nat1:brw1`, ICE-CONTROLLING,
PRIORITY, USE-CANDIDATE. -/
def nominating : Bytes := browserCheck [uname "nat1:brw1", ctlg 9, prio 1853824767, useCand]

example : serverCheck toyMac (native .controlled) nominating = .success .controlled 1853824767 true := by
  decide +kernel
-- Without USERNAME: 400. With another agent's fragment first: 401.
example : serverCheck toyMac (native .controlled)
    (browserCheck [ctlg 9, prio 1853824767, useCand]) = .error 400 := by decide +kernel
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "zzzz:brw1", ctlg 9, prio 1853824767]) = .error 401 := by decide +kernel
-- Signed with the browser's own password instead of the receiver's: 401.
example : serverCheck toyMac (native .controlled)
    (mkSigned (ascii "browserpasswordbrowserp") msgBindingRequest tid1
      [uname "nat1:brw1", ctlg 9, prio 1853824767]) = .error 401 := by decide +kernel
-- No PRIORITY: 400.
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ctlg 9]) = .error 400 := by decide +kernel
-- No FINGERPRINT: discarded.
example : serverCheck toyMac (native .controlled)
    (appendIntegrity toyMac (ascii "nativepasswordnativepass")
      (mkMsg msgBindingRequest tid1 [uname "nat1:brw1", ctlg 9, prio 1853824767])) = .discard := by
  decide +kernel
-- Role conflict (§7.3.1.1): both controlling. The native tiebreaker 5 is below the
-- browser's 9, so the native agent switches; with a browser tiebreaker of 3 it answers 487.
example : serverCheck toyMac (native .controlling)
    (browserCheck [uname "nat1:brw1", ctlg 9, prio 1853824767]) =
      .success .controlled 1853824767 false := by decide +kernel
example : serverCheck toyMac (native .controlling)
    (browserCheck [uname "nat1:brw1", ctlg 3, prio 1853824767]) = .error 487 := by decide +kernel
-- Both controlled: 5 < 9, so the native agent answers 487.
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ctld 9, prio 1853824767, useCand]) = .error 487 := by
  decide +kernel

/-! ## Sending a check (§7.1, §7.2) -/

/-- A browser-style check from the native agent's point of view: what §7.1 asks it to
send as controlling agent nominating a pair. -/
def nativeCheckOk : Bytes :=
  mkSigned (ascii "browserpasswordbrowserp") msgBindingRequest tid2
    [uname "brw1:nat1", ctlg 5, prio 1853824767, useCand]

example : requestOk toyMac (native .controlling) 1853824767 true nativeCheckOk = true := by
  decide +kernel
-- Not nominating, it must not carry USE-CANDIDATE.
example : requestOk toyMac (native .controlling) 1853824767 false nativeCheckOk = false := by
  decide +kernel
-- PRIORITY must be the agent's own peer-reflexive priority: an in-range other value fails.
example : requestOk toyMac (native .controlling) (prflxPriority 65535 1) true nativeCheckOk = false := by
  decide +kernel
-- PRIORITY 0 is out of range whatever the formula.
example : requestOk toyMac (native .controlling) 0 true
    (mkSigned (ascii "browserpasswordbrowserp") msgBindingRequest tid2
      [uname "brw1:nat1", ctlg 5, prio 0, useCand]) = false := by decide +kernel

/-! ## Malformed ICE attributes (§16.1) -/

-- A USE-CANDIDATE with content, or a role attribute of the wrong size: 400, not absence.
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ctlg 9, prio 1853824767, ⟨attrUseCandidate, [1, 2, 3, 4]⟩]) =
      .error 400 := by decide +kernel
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ⟨attrIceControlling, [0, 0, 0, 9]⟩, prio 1853824767]) =
      .error 400 := by decide +kernel
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ctlg 9, ⟨attrPriority, [0, 1]⟩]) = .error 400 := by
  decide +kernel
-- A controlled agent's check carrying a non-empty USE-CANDIDATE is not a conforming request.
example : requestOk toyMac (native .controlled) 1853824767 false
    (mkSigned (ascii "browserpasswordbrowserp") msgBindingRequest tid2
      [uname "brw1:nat1", ctld 5, prio 1853824767, ⟨attrUseCandidate, [1, 2, 3, 4]⟩]) = false := by
  decide +kernel
-- Nor is a controlling agent's check carrying a malformed ICE-CONTROLLED as well.
example : requestOk toyMac (native .controlling) 1853824767 false
    (mkSigned (ascii "browserpasswordbrowserp") msgBindingRequest tid2
      [uname "brw1:nat1", ctlg 5, ⟨attrIceControlled, [0, 0, 0, 1]⟩, prio 1853824767]) = false := by
  decide +kernel

-- No role attribute, or both: 400 (a controlled receiver must not nominate on such a request).
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", prio 1853824767, useCand]) = .error 400 := by decide +kernel
example : serverCheck toyMac (native .controlled)
    (browserCheck [uname "nat1:brw1", ctlg 9, ctld 9, prio 1853824767]) = .error 400 := by
  decide +kernel

/-! ## Responses (§7.2.5) -/

/-- The native agent's host base, 10.0.0.1:5000. -/
def addrA : TransportAddress := ⟨1, 5000, [10, 0, 0, 1]⟩
/-- The browser's candidate, 192.0.2.2:6000. -/
def addrB : TransportAddress := ⟨1, 6000, [192, 0, 2, 2]⟩
/-- What a NAT maps the native base to, 198.51.100.7:40000. -/
def addrM : TransportAddress := ⟨1, 40000, [198, 51, 100, 7]⟩
/-- Another address, 203.0.113.9:7000. -/
def addrC : TransportAddress := ⟨1, 7000, [203, 0, 113, 9]⟩

/-- A nominating check sent by a controlling native agent from `addrA` to `addrB`. -/
def sent1 : SentCheck :=
  ⟨tid2, ascii "browserpasswordbrowserp", .controlling, true, false, addrA, addrB, 0⟩

/-- A success response to `sent1` reporting the mapped address `addrM`. -/
def success2 : Bytes := mkSigned (ascii "browserpasswordbrowserp") msgBindingSuccess tid2
  [⟨attrXorMappedAddress, encodeXorAddress tid2 addrM⟩]
/-- A success response to `sent1` without XOR-MAPPED-ADDRESS. -/
def successNoMapped : Bytes := mkSigned (ascii "browserpasswordbrowserp") msgBindingSuccess tid2 []
/-- A 487 response to `sent1`. -/
def roleConflict2 : Bytes :=
  mkSigned (ascii "browserpasswordbrowserp") msgBindingError tid2 [⟨attrErrorCode, [0, 0, 4, 87]⟩]

-- Symmetric: the check succeeds with mapped address `addrM` and, as USE-CANDIDATE was sent by
-- the controlling agent, its valid pair is nominated. The valid pair is (addrM, addrB), not
-- the checked pair (addrA, addrB).
example : clientResponse toyMac sent1 success2 addrB addrA = .succeeded addrM true := by
  decide +kernel
example : validPairOf sent1 addrM = (addrM, addrA, addrB, 0) := by decide +kernel
-- From another address: the pair fails. Without XOR-MAPPED-ADDRESS: the pair fails.
example : clientResponse toyMac sent1 success2 addrC addrA = .failed := by
  decide +kernel
example : clientResponse toyMac sent1 successNoMapped addrB addrA = .failed := by
  decide +kernel
-- 487: switch to controlled.
example : clientResponse toyMac sent1 roleConflict2 addrB addrA =
    .roleSwitch .controlled := by decide +kernel
-- Signed with another password than the request used: discarded.
example : clientResponse toyMac { sent1 with pwd := ascii "older" } success2 addrB addrA =
    .discard := by decide +kernel
-- Another transaction: discarded.
example : clientResponse toyMac { sent1 with tid := tid1 } success2 addrB addrA =
    .discard := by decide +kernel

-- What the browser must answer to a native check that arrived from `addrM`: a success
-- response with that transaction ID and XOR-MAPPED-ADDRESS `addrM`, signed with the
-- browser's own password, without USERNAME.
example : responseOk toyMac (browser .controlled) tid2 addrM success2 = true := by decide +kernel
example : responseOk toyMac (browser .controlled) tid2 addrA success2 = false := by decide +kernel
example : responseOk toyMac (browser .controlled) tid1 addrM success2 = false := by decide +kernel
example : responseOk toyMac (browser .controlled) tid2 addrM successNoMapped = false := by
  decide +kernel
example : responseOk toyMac (browser .controlled) tid2 addrM
    (mkSigned (ascii "browserpasswordbrowserp") msgBindingSuccess tid2
      [⟨attrXorMappedAddress, encodeXorAddress tid2 addrM⟩, uname "brw1:nat1"]) = false := by
  decide +kernel

/-! ## Nomination (§7.3.1.5, §8.1.1, §8.1.2) -/

/-- A host pair without a NAT: local candidate `addrA` with base `addrA`, remote candidate 0 at
`addrB`. -/
def kA : PairAddrs := (addrA, addrA, addrB, 0)
/-- The valid pair of a check from base `addrA` whose response reported the mapping `addrM`. -/
def kM : PairAddrs := (addrM, addrA, addrB, 0)
/-- Another checked pair, from `addrC`. -/
def kC : PairAddrs := (addrC, addrC, addrB, 0)
/-- The host pair to remote candidate 1, which shares `addrB` with remote candidate 0. -/
def kA' : PairAddrs := (addrA, addrA, addrB, 1)

/-- A controlled agent with a one-component data stream and a checklist of two pairs, `kA` and
`kC`, before any check. Candidate priorities below are small stand-ins; only their order
matters. -/
def fresh2 : CState := CState.init .controlled [1] [(1, kA), (1, kC)]

example : validPairOf sent1 addrM = kM := by decide +kernel

-- The check of kA constructs valid pair kM; kA is nominated, so kM is selected. kC succeeds
-- later (valid pair kC) but is not nominated.
example : specSelected (specRun fresh2 [.success (1, kA) kM 9 9 false, .nominate (1, kA),
    .success (1, kC) kC 10 10 false]) 1 = some (1, kM) := by decide +kernel
-- A nomination before success: the success of the pair's triggered check, which carries the
-- nomination, nominates its valid pair.
example : specSelected (specRun fresh2 [.nominate (1, kA)]) 1 = none := by decide +kernel
example : specSelected (specRun fresh2 [.nominate (1, kA), .success (1, kA) kM 9 9 true]) 1 =
    some (1, kM) := by decide +kernel
-- A response to the pair's earlier, ordinary check that arrives while the
-- nomination-triggered check is pending nominates nothing; the triggered check's success does.
example : specSelected (specRun fresh2 [.nominate (1, kA), .success (1, kA) kA 9 9 false]) 1 =
    none := by decide +kernel
example : specSelected (specRun fresh2 [.nominate (1, kA), .success (1, kA) kA 9 9 false,
    .success (1, kA) kA 9 9 true]) 1 = some (1, kA) := by decide +kernel
-- A controlling agent does not process USE-CANDIDATE (§7.3.1.5 is the controlled agent's).
example : (specRun (CState.init .controlling [1] [(1, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kA)]).validList = [⟨(1, kA), 10, 10, false⟩] := by
  decide +kernel
-- Two nominations in one component: the higher-priority valid pair is selected.
example : specSelected (specRun fresh2 [.success (1, kA) kM 9 9 false, .nominate (1, kA),
    .success (1, kC) kC 10 10 false, .nominate (1, kC)]) 1 = some (1, kC) := by decide +kernel
-- Nominating pairs whose checks have not succeeded adds nothing to the valid list.
example : (specRun fresh2 [.nominate (1, kA), .nominate (1, kC)]).validList = [] := by
  decide +kernel
-- Two remote candidates sharing `addrB` give two valid pairs; nominating one selects it.
example : specSelected (specRun (CState.init .controlled [1] [(1, kA), (1, kA')])
    [.success (1, kA) kA 10 10 false, .success (1, kA') kA' 9 9 false, .nominate (1, kA')]) 1 =
      some (1, kA') := by decide +kernel

-- Pair priorities follow the current role (§6.1.2.3). With candidate
-- priorities (1, 2) for kA and (2, 1) for kC, both nominated, the controlled agent ranks kA
-- higher (G is the remote candidate); after a switch to controlling it ranks kC higher.
example : specSelected (specRun fresh2 [.success (1, kA) kA 1 2 false,
    .success (1, kC) kC 2 1 false, .nominate (1, kA), .nominate (1, kC)]) 1 = some (1, kA) := by
  decide +kernel
example : specSelected (specRun fresh2 [.success (1, kA) kA 1 2 false,
    .success (1, kC) kC 2 1 false, .nominate (1, kA), .nominate (1, kC),
    .roleSwitch .controlling]) 1 = some (1, kC) := by decide +kernel

/-- Component 2's candidates (RTP and RTCP on different ports). -/
def kA2 : PairAddrs :=
  (⟨1, 5001, [10, 0, 0, 1]⟩, ⟨1, 5001, [10, 0, 0, 1]⟩, ⟨1, 6001, [192, 0, 2, 2]⟩, 2)

/-- A controlled agent with a two-component data stream and one pair per component. -/
def fresh12 : CState := CState.init .controlled [1, 2] [(1, kA), (2, kA2)]

-- Two components: each gets its own selected pair once both are nominated.
example : specSelected (specRun fresh12 [.success (1, kA) kA 10 10 false, .nominate (1, kA),
    .success (2, kA2) kA2 9 9 false, .nominate (2, kA2)]) 1 = some (1, kA) := by decide +kernel
example : specSelected (specRun fresh12 [.success (1, kA) kA 10 10 false, .nominate (1, kA),
    .success (2, kA2) kA2 9 9 false, .nominate (2, kA2)]) 2 = some (2, kA2) := by decide +kernel
-- Only one of two components nominated: nothing is selected yet, in either component.
example : specSelected (specRun fresh12 [.success (1, kA) kA 10 10 false,
    .success (2, kA2) kA2 9 9 false, .nominate (2, kA2)]) 2 = none := by decide +kernel
example : specSelected (specRun fresh12 [.success (1, kA) kA 10 10 false,
    .success (2, kA2) kA2 9 9 false, .nominate (2, kA2)]) 1 = none := by decide +kernel
-- Equal candidates in two components are two valid pairs, each selected in its own component.
example : specSelected (specRun (CState.init .controlled [1, 2] [(1, kA), (2, kA)])
    [.success (1, kA) kA 10 10 false, .success (2, kA) kA 9 9 false, .nominate (2, kA),
      .nominate (1, kA)]) 2 = some (2, kA) := by decide +kernel

-- A checklist pair equal to the constructed valid pair is Succeeded too (§7.2.5.3.3), so a
-- nomination of it takes effect at once.
example : (specRun (CState.init .controlled [1] [(1, kA), (1, kM)])
    [.success (1, kA) kM 9 9 false]).checklist = [⟨(1, kA), some kM⟩, ⟨(1, kM), some kM⟩] := by
  decide +kernel
example : specSelected (specRun (CState.init .controlled [1] [(1, kA), (1, kM)])
    [.success (1, kA) kM 9 9 false, .nominate (1, kM)]) 1 = some (1, kM) := by decide +kernel
-- A nomination of kM before its check succeeds; kA's check then constructs
-- kM, which becomes Succeeded, so a repeated nomination takes effect at once; without it, the
-- success of kM's triggered check, which carries the nomination, nominates kM.
example : specSelected (specRun (CState.init .controlled [1] [(1, kA), (1, kM)])
    [.nominate (1, kM), .success (1, kA) kM 9 9 false, .nominate (1, kM)]) 1 = some (1, kM) := by
  decide +kernel
example : specSelected (specRun (CState.init .controlled [1] [(1, kA), (1, kM)])
    [.nominate (1, kM), .success (1, kA) kM 9 9 false, .success (1, kM) kM 9 9 true]) 1 =
      some (1, kM) := by decide +kernel
-- A data stream with two components whose checklist has pairs only for component 1: nominating
-- component 1 selects nothing, since component 2 has no nominated pair (§8.1.2).
example : specSelected (specRun (CState.init .controlled [1, 2] [(1, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kA)]) 1 = none := by decide +kernel
example : specSelected (specRun (CState.init .controlled [1] [(1, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kA)]) 1 = some (1, kA) := by decide +kernel
-- A pair of a number that is no component of the stream is never selected.
example : specSelected (specRun (CState.init .controlled [1] [(1, kA), (3, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kA), .success (3, kA) kA 9 9 false,
      .nominate (3, kA)]) 3 = none := by decide +kernel
-- A stream without components never selects.
example : specSelected (specRun (CState.init .controlled [] [(1, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kA)]) 1 = none := by decide +kernel

/-- The state of the review counterexample to the earlier invariant: a component-1 pair that is not
Succeeded, and a component-2 valid pair with the same candidates. A pair can no longer record a
valid pair without being Succeeded, or one of another component. -/
def unsucceeded : CState :=
  ⟨.controlled, [1, 2], [⟨(1, kA), none⟩], [⟨(2, kA), 10, 10, false⟩]⟩

-- Nominating the pair changes nothing: its triggered check carries the nomination.
example : specStep unsucceeded (.nominate (1, kA)) = unsucceeded := by decide +kernel
-- That check's success nominates the component-1 valid pair, not the component-2 one.
example : (specRun unsucceeded [.nominate (1, kA), .success (1, kA) kA 9 9 true]).validList =
    [⟨(2, kA), 10, 10, false⟩, ⟨(1, kA), 9, 9, true⟩] := by decide +kernel

/-- A pair whose check succeeded and constructed `kM`, with `kM` missing from the valid list. -/
def lost : CState := ⟨.controlled, [1], [⟨(1, kA), some kM⟩], []⟩

-- It is not consistent, and nominating the pair would nominate nothing.
example : ¬lost.Consistent := fun h => by
  obtain ⟨_, hv, _⟩ := h _ (List.mem_singleton_self _) _ rfl
  cases hv
example : (specStep lost (.nominate (1, kA))).validList = [] := by decide +kernel

/-! ## A learned peer-reflexive remote candidate (§7.3.1.3, §7.3.1.4) -/

/-- The browser's signaled candidates as the native agent knows them; two share `addrB`
(identifiers 0 and 1). -/
def remotes : List RemoteCand := [⟨addrB, 1, 2130706431⟩, ⟨addrB, 1, 1686052607⟩]
/-- A browser address the native agent was not told about, 203.0.113.50:9000. -/
def addrP : TransportAddress := ⟨1, 9000, [203, 0, 113, 50]⟩

-- A nominating request from addrP on a component-1 candidate: a new peer-reflexive remote
-- candidate with identifier 2 and the request's PRIORITY. From addrB: candidate 0, nothing new.
example : learnRemote remotes addrP 1 1853824767 = (remotes ++ [⟨addrP, 1, 1853824767⟩], 2) := by
  decide +kernel
example : learnRemote remotes addrB 1 1853824767 = (remotes, 0) := by decide +kernel
-- Learning another candidate later keeps identifier 2 on addrP.
example : (learnRemote (remotes ++ [⟨addrP, 1, 1853824767⟩]) addrC 1 1853824767).1[2]? =
    some ⟨addrP, 1, 1853824767⟩ := by decide +kernel

/-- The controlled native agent's triggered check of the §7.3.1.4 pair from `addrA` to the
learned candidate 2 at `addrP`, sent because the request carried USE-CANDIDATE. -/
def sentP : SentCheck :=
  ⟨tid2, ascii "browserpasswordbrowserp", .controlled, false, true, addrA, addrP, 2⟩
/-- The browser's success response, reporting the native base unmapped. -/
def successP : Bytes := mkSigned (ascii "browserpasswordbrowserp") msgBindingSuccess tid2
  [⟨attrXorMappedAddress, encodeXorAddress tid2 addrA⟩]
/-- The candidates of that pair. -/
def kP : PairAddrs := (addrA, addrA, addrP, 2)

-- The triggered check succeeds, nominated, and its valid pair carries identifier 2. The same
-- response to an ordinary check of the pair (not triggered by USE-CANDIDATE) is not nominated:
-- this flag is what the success event carries.
example : clientResponse toyMac sentP successP addrP addrA = .succeeded addrA true := by
  decide +kernel
example : clientResponse toyMac { sentP with triggeredByNomination := false } successP addrP addrA =
    .succeeded addrA false := by decide +kernel
example : validPairOf sentP addrA = kP := by decide +kernel
-- A request without USE-CANDIDATE from the learned candidate inserts its pair (§7.3.1.4), so the
-- success of the pair's triggered check adds a valid pair; a later nomination takes effect at once.
example : specSelected (specRun (CState.init .controlled [1] [(1, kA)])
    [.request (1, kP), .success (1, kP) kP 9 9 false, .nominate (1, kP)]) 1 = some (1, kP) := by
  decide +kernel
-- Without that request the success is of no checklist pair and changes nothing.
example : (specRun (CState.init .controlled [1] [(1, kA)])
    [.success (1, kP) kP 9 9 false]).validList = [] := by decide +kernel
-- The pair was not on the checklist: the nominating request inserts it (§7.3.1.4), and the
-- success of its triggered check nominates its valid pair, which is selected.
example : (specRun (CState.init .controlled [1] [(1, kA)]) [.nominate (1, kP)]).checklist =
    [⟨(1, kA), none⟩, ⟨(1, kP), none⟩] := by decide +kernel
example : specSelected (specRun (CState.init .controlled [1] [(1, kA)])
    [.success (1, kA) kA 10 10 false, .nominate (1, kP), .success (1, kP) kP 9 9 true]) 1 =
      some (1, kP) := by decide +kernel

-- The controlling agent's regular nomination. A successful check of kA, then the same check
-- repeated with USE-CANDIDATE, twice: allowed.
example : nominationDisciplined [] [] []
    [⟨1, kA, false, some kM⟩, ⟨1, kA, true, some kM⟩, ⟨1, kA, true, some kM⟩] = true := by
  decide +kernel
-- Nominating a pair whose check never succeeded before: a violation.
example : nominationDisciplined [] [] [] [⟨1, kA, true, some kM⟩] = false := by decide +kernel
example : nominationDisciplined [] [] [] [⟨1, kC, false, some kC⟩, ⟨1, kA, true, some kA⟩] =
    false := by decide +kernel
-- Two nominating checks of one pair whose responses report different mappings nominate two
-- valid pairs: a violation.
example : nominationDisciplined [] [] []
    [⟨1, kA, false, some kA⟩, ⟨1, kA, true, some kA⟩, ⟨1, kA, true, some kM⟩] = false := by
  decide +kernel
-- A failed USE-CANDIDATE check of one pair, then a nomination of another: a violation.
example : nominationDisciplined [] [] []
    [⟨1, kA, false, some kA⟩, ⟨1, kC, false, some kC⟩, ⟨1, kA, true, none⟩, ⟨1, kC, true, some kC⟩] =
      false := by decide +kernel
-- Another component is separate.
example : nominationDisciplined [] [] []
    [⟨1, kA, false, some kA⟩, ⟨2, kA2, false, some kA2⟩, ⟨1, kA, true, some kA⟩,
      ⟨2, kA2, true, some kA2⟩] = true := by decide +kernel

end IceTest
