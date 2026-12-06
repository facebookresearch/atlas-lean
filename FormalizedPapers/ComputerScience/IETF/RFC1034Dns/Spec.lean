/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Basic

/-!
Executable reference for authoritative answering: RFC 1034 §4.3.2 steps 2 and 3, each match within
the zone chosen (RFC 4592 §3.1), wildcards as clarified by RFC 4592 §3.3, CNAME restarts and loops
(RFC 1034 §3.6.2) and negative answers (RFC 2308 §2.1, §2.2, §3). Recursion (step 1, 4, 5) and the
additional section (step 6) are out of scope; this is a server holding only authoritative data.
-/

namespace Dns

/-- Step 3b: the highest cut strictly below `apex` on the path from `apex` down to `q`. -/
def highestCut (z : Zone) (apex : Name) : Name → Option Name
  | [] => if [] = apex then none else if isCut z [] then some [] else none
  | l :: t =>
    if l :: t = apex then none
    else match highestCut z apex t with
      | some c => some c
      | none => if isCut z (l :: t) then some (l :: t) else none

/-- The result of matching one name (RFC 1034 §4.3.2 steps 2 and 3). -/
inductive Lookup where
  /-- No zone is the nearest ancestor of QNAME; an authoritative-only server refuses. -/
  | refused
  /-- Step 3b: the name is at or below the delegation `cut`. -/
  | referral (cut : Name)
  /-- Step 3a (node `q`) or 3c (node `*.ce`): the selected records, owners not yet rewritten. -/
  | found (apex : Name) (rrs : List RR)
  /-- Step 3c with no source of synthesis. -/
  | nxdomain (apex : Name)
deriving DecidableEq, Repr

/-- The records of `node` returned for `qtype`: the CNAME when the node is an alias and QTYPE is
neither CNAME nor `*` (step 3a, RFC 1034 §3.6.2), otherwise every record matching QTYPE
(RFC 1034 §3.7.1). -/
def selectAt (z : Zone) (node : Name) (qtype : UInt16) : List RR :=
  let here := rrsAt z node
  if !decide (qtype = RRType.CNAME) && !decide (qtype = RRType.ANY) &&
      here.any (fun r => decide (r.rtype = RRType.CNAME)) then
    here.filter fun r => decide (r.rtype = RRType.CNAME)
  else here.filter fun r => decide (qtype = RRType.ANY) || decide (r.rtype = qtype)

/-- Whether a record belongs to the zone at `apex`: its owner's nearest held apex is `apex`, or it is
an NS record at the apex of a zone directly below. One record list holds every held zone, so a
child's apex NS records stand for the parent's delegation (RFC 1034 §4.2.1). -/
def inZone (z : Zone) (apex : Name) (r : RR) : Bool :=
  decide (nearest (isApex z) r.owner = some apex) ||
    decide (r.rtype = RRType.NS) && isApex z r.owner &&
      decide (nearest (isApex z) r.owner.tail = some apex)

/-- The records of the zone at `apex`: step 3 runs within the zone step 2 chose (RFC 4592 §3.1). -/
def zoneData (z : Zone) (apex : Name) : Zone := z.filter (inZone z apex)

/-- Step 3a, or 3c, within the zone: the closest encloser is the longest existing ancestor of QNAME,
and the only possible source of synthesis is `*.<closest encloser>` (RFC 4592 §3.3.1). A source
of synthesis that owns NS, a delegation, synthesizes nothing: a wildcard apex is never a source
(RFC 4592 §4.1), and wildcard NS is undefined (§4.2), so NODATA there is a policy. -/
def matchZone (z : Zone) (apex q : Name) (qtype : UInt16) : Lookup :=
  if «exists» (zoneData z apex) q then .found apex (selectAt (zoneData z apex) q qtype)
  else match nearest («exists» (zoneData z apex)) q with
    | some ce =>
      if «exists» (zoneData z apex) (star :: ce) then
        if isCut (zoneData z apex) (star :: ce) then .found apex []
        else .found apex (selectAt (zoneData z apex) (star :: ce) qtype)
      else .nxdomain apex
    | none => .nxdomain apex

/-- Steps 2 and 3: the nearest zone, a referral at the highest cut below it, or matching. -/
def lookup (z : Zone) (q : Name) (qtype : UInt16) : Lookup :=
  match nearest (isApex z) q with
  | none => .refused
  | some apex =>
    match highestCut z apex q with
    | some c => .referral c
    | none => matchZone z apex q qtype

/-- A response: RCODE, the AA bit and the answer and authority sections. -/
structure Response where
  /-- The RCODE (`RCode`). -/
  rcode : Nat
  /-- The AA (authoritative answer) bit. -/
  aa : Bool
  /-- The answer section. -/
  answer : List RR
  /-- The authority section. -/
  authority : List RR
deriving DecidableEq, Repr

/-- RFC 2308 §3: the SOA of the zone, with TTL `min(SOA TTL, SOA MINIMUM)`. -/
def negativeSoa (z : Zone) (apex : Name) : List RR :=
  ((rrsAt z apex).filter fun r => decide (r.rtype = RRType.SOA)).take 1 |>.map fun r =>
    match r.data with
    | .soa m => { r with ttl := min r.ttl m }
    | _ => r

/-- Step 3b: the NS records of the subzone. -/
def referralNs (z : Zone) (cut : Name) : List RR :=
  (rrsAt z cut).filter fun r => decide (r.rtype = RRType.NS)

/-- The canonical name to restart at, when the selected records are CNAMEs naming one target and
QTYPE does not match CNAME (step 3a; RFC 4592 §3.3.3 for a synthesized CNAME). A node's records
form a set (RFC 1034 §3.6), so repeated copies of one CNAME restart like a single one. -/
def restartAt (qtype : UInt16) : List RR → Option Name
  | [] => none
  | r :: rest =>
    if decide (r.rtype = RRType.CNAME) && !decide (qtype = RRType.CNAME) &&
        !decide (qtype = RRType.ANY) &&
        rest.all (fun x => decide (x.rtype = RRType.CNAME) && decide (x.data = r.data)) then
      match r.data with
      | .target t => some t
      | _ => none
    else none

/-- RFC 1034 §4.3.2 3c gives a name error only for the original QNAME ("Otherwise just exit");
the RFC 2308 §2.1 examples (and RFC 6604) set NXDOMAIN for the last name of a CNAME chain. -/
inductive CnameRcode where
  | original
  | final
deriving DecidableEq, Repr

/-- The specified outcome: a response, or a CNAME loop "signalled as an error" (§3.6.2). -/
inductive Answer where
  | response (r : Response)
  | loop
deriving DecidableEq, Repr

/-- Answer `q`, restarting at canonical names. `seen` holds the names already answered and
`acc` their records. Running out of `fuel` is reported as a loop; `respond` passes enough. -/
def chain (pol : CnameRcode) (z : Zone) (qtype : UInt16) :
    Nat → List Name → List RR → Name → Answer
  | 0, _, _, _ => .loop
  | f + 1, seen, acc, q =>
    let first := seen.isEmpty
    match lookup z q qtype with
    | .refused =>
      .response (if first then ⟨RCode.refused, false, [], []⟩ else ⟨RCode.noError, true, acc, []⟩)
    | .referral c => .response ⟨RCode.noError, !first, acc, referralNs z c⟩
    | .found apex rrs =>
      let here := rrs.map fun r => { r with owner := q }
      match restartAt qtype rrs with
      | some t =>
        if (q :: seen).any (fun m => decide (m = t)) then .loop
        else chain pol z qtype f (q :: seen) (acc ++ here) t
      | none =>
        .response ⟨RCode.noError, true, acc ++ here, if rrs.isEmpty then negativeSoa z apex else []⟩
    | .nxdomain apex =>
      .response ⟨if first || decide (pol = .final) then RCode.nxDomain else RCode.noError, true, acc,
        negativeSoa z apex⟩

/-- The specified answer to `q`. `z.length + 1` steps suffice: each restart follows a different
CNAME record of `z`, or the name repeats (argued, not proved). -/
def respond (pol : CnameRcode) (z : Zone) (q : Name) (qtype : UInt16) : Answer :=
  chain pol z qtype (z.length + 1) [] [] q

end Dns
