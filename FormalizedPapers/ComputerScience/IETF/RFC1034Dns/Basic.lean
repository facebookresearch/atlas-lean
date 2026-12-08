/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
Shared vocabulary for the RFC 1034/1035/2308/4592 specification and the FBDNS model:
domain names, record types, response codes, resource records and zones.
-/

namespace Dns

/-- A label is its octets. FBDNS lowercases names it looks up (coredns `request.Name`, for the
query and each CNAME target) and the data compiler lowercases owner keys (`makedomainkey`). The
model takes every name, RDATA names included, as lowercase and compares labels octet for octet. -/
abbrev Label := List UInt8

/-- A domain name, leftmost label first; `[]` is the root (RFC 1034 §3.1). The parent of
`l :: n` is `n`, so the ancestors-or-self of a name are its suffixes (`List.IsSuffix`). -/
abbrev Name := List Label

/-- The asterisk label `*` (RFC 4592 §2.1.1). -/
def star : Label := [42]

/-! TYPE values (RFC 1035 §3.2.2, §3.2.3; AAAA RFC 3596, SRV RFC 2782, DS RFC 4034, SVCB and
HTTPS RFC 9460). -/
namespace RRType
/-- TYPE `A`, a host address (RFC 1035 §3.2.2). -/
def A : UInt16 := 1
/-- TYPE `NS`, an authoritative name server (RFC 1035 §3.2.2). -/
def NS : UInt16 := 2
/-- TYPE `CNAME`, the canonical name for an alias (RFC 1035 §3.2.2). -/
def CNAME : UInt16 := 5
/-- TYPE `SOA`, the start of a zone of authority (RFC 1035 §3.2.2). -/
def SOA : UInt16 := 6
/-- TYPE `PTR`, a domain name pointer (RFC 1035 §3.2.2). -/
def PTR : UInt16 := 12
/-- TYPE `MX`, mail exchange (RFC 1035 §3.2.2). -/
def MX : UInt16 := 15
/-- TYPE `TXT`, text strings (RFC 1035 §3.2.2). -/
def TXT : UInt16 := 16
/-- TYPE `AAAA`, an IPv6 address (RFC 3596 §2.1). -/
def AAAA : UInt16 := 28
/-- TYPE `SRV`, a service location (RFC 2782). -/
def SRV : UInt16 := 33
/-- TYPE `DS`, a delegation signer (RFC 4034 §5). -/
def DS : UInt16 := 43
/-- TYPE `SVCB`, a service binding (RFC 9460). -/
def SVCB : UInt16 := 64
/-- TYPE `HTTPS`, a service binding for HTTPS (RFC 9460). -/
def HTTPS : UInt16 := 65
/-- QTYPE `*` (RFC 1035 §3.2.3), `dns.TypeANY`. -/
def ANY : UInt16 := 255
end RRType

/-! RCODE values (RFC 1035 §4.1.1). -/
namespace RCode
/-- RCODE 0, no error condition. -/
def noError : Nat := 0
/-- RCODE 2, server failure. -/
def servFail : Nat := 2
/-- RCODE 3, name error (NXDOMAIN, RFC 2308 §1). -/
def nxDomain : Nat := 3
/-- RCODE 5, refused. -/
def refused : Nat := 5
end RCode

/-- RDATA, abstracted to what answering depends on: the domain name of a CNAME and the SOA
MINIMUM field (RFC 2308 §4). Everything else is opaque octets. -/
inductive RData where
  | target (name : Name)
  | soa (minimum : Nat)
  | other (bytes : List UInt8)
deriving DecidableEq, Repr

/-- The RDATA is a domain name, as a CNAME's is (RFC 1035 §3.3.1). -/
def RData.isTarget : RData → Bool
  | .target _ => true
  | _ => false

/-- The RDATA is an SOA's, abstracted to its MINIMUM (RFC 1035 §3.3.13). -/
def RData.isSoa : RData → Bool
  | .soa _ => true
  | _ => false

/-- A resource record of class IN (RFC 1035 §3.2.1). -/
structure RR where
  /-- The owner name. -/
  owner : Name
  /-- The TYPE (`RRType`). -/
  rtype : UInt16
  /-- The TTL in seconds (wire: `uint32`). -/
  ttl : Nat
  /-- The RDATA. -/
  data : RData
deriving DecidableEq, Repr

/-- The authoritative data a server holds, as one list of records (several zones may be
present; zone apexes are the owners of SOA records). -/
abbrev Zone := List RR

/-- The records owned by `n`. -/
def rrsAt (z : Zone) (n : Name) : List RR := z.filter fun r => decide (r.owner = n)

/-- `n` owns at least one record. -/
def owns (z : Zone) (n : Name) : Bool := z.any fun r => decide (r.owner = n)

/-- RFC 4592 §2.2.3: a name exists iff it owns records or has descendants that do. -/
def «exists» (z : Zone) (n : Name) : Bool := z.any fun r => decide (n <:+ r.owner)

/-- `n` owns an SOA record: it is a zone apex held by this server. -/
def isApex (z : Zone) (n : Name) : Bool := (rrsAt z n).any fun r => decide (r.rtype = RRType.SOA)

/-- `n` owns NS records: a zone apex or a delegation point (RFC 1034 §4.2.1). -/
def isCut (z : Zone) (n : Name) : Bool := (rrsAt z n).any fun r => decide (r.rtype = RRType.NS)

/-- The longest ancestor-or-self of `q` satisfying `p`, found by walking towards the root. -/
def nearest (p : Name → Bool) : Name → Option Name
  | [] => if p [] then some [] else none
  | l :: t => if p (l :: t) then some (l :: t) else nearest p t

end Dns
