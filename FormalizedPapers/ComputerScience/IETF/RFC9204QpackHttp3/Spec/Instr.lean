/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Table

/-!
# QPACK instructions (RFC 9204 §2.1.2, §2.2.1, §4.3, §4.4, §4.5)

Instruction kinds by their leading bits (§4.3, §4.4, §4.5.2-4.5.6), the static table of
Appendix A, the effect of each encoder instruction on the decoder's table once its integers and
strings are decoded (§4.3.1-4.3.4), the encoder's Known Received Count under Insert Count
Increment and Section Acknowledgment (§2.1.4, §4.4.1, §4.4.3), and the decoder's blocked-streams
limit (§2.2.1).
-/

set_option autoImplicit false

namespace ProxygenH3

/-- §4.3 encoder instructions. -/
inductive EncKind where
  | setCapacity | insertNameRef | insertLiteral | duplicate
  deriving DecidableEq, Repr

/-- §4.4 decoder instructions. -/
inductive DecKind where
  | sectionAck | streamCancel | insertCountInc
  deriving DecidableEq, Repr

/-- §4.5.2-4.5.6 field line representations. -/
inductive LineKind where
  | indexed | indexedPost | literalNameRef | literalPostNameRef | literalLiteral
  deriving DecidableEq, Repr

namespace Spec

/-- Figures 3-6 of §4.3: the kind, the prefix length of its integer, and which bit is `T`
(name reference) or `H` (literal name). -/
def encKind (b : UInt8) : EncKind × Nat :=
  if b.toNat / 128 = 1 then (.insertNameRef, 6)
  else if b.toNat / 64 = 1 then (.insertLiteral, 5)
  else if b.toNat / 32 = 1 then (.setCapacity, 5)
  else (.duplicate, 5)

/-- Figures 7-9 of §4.4. -/
def decKind (b : UInt8) : DecKind × Nat :=
  if b.toNat / 128 = 1 then (.sectionAck, 7)
  else if b.toNat / 64 = 1 then (.streamCancel, 6)
  else (.insertCountInc, 6)

/-- Figures 13-17 of §4.5: the kind and the prefix length of its index or name length. -/
def lineKind (b : UInt8) : LineKind × Nat :=
  if b.toNat / 128 = 1 then (.indexed, 6)
  else if b.toNat / 64 = 1 then (.literalNameRef, 4)
  else if b.toNat / 32 = 1 then (.literalLiteral, 3)
  else if b.toNat / 16 = 1 then (.indexedPost, 4)
  else (.literalPostNameRef, 3)

/-- Appendix A (Table 4), the static table: (name, value) pairs in index order, since the QPACK
static table is indexed from 0 (§3.1). -/
def staticTable : List (String × String) :=
  [(":authority", ""),  -- 0
   (":path", "/"),  -- 1
   ("age", "0"),  -- 2
   ("content-disposition", ""),  -- 3
   ("content-length", "0"),  -- 4
   ("cookie", ""),  -- 5
   ("date", ""),  -- 6
   ("etag", ""),  -- 7
   ("if-modified-since", ""),  -- 8
   ("if-none-match", ""),  -- 9
   ("last-modified", ""),  -- 10
   ("link", ""),  -- 11
   ("location", ""),  -- 12
   ("referer", ""),  -- 13
   ("set-cookie", ""),  -- 14
   (":method", "CONNECT"),  -- 15
   (":method", "DELETE"),  -- 16
   (":method", "GET"),  -- 17
   (":method", "HEAD"),  -- 18
   (":method", "OPTIONS"),  -- 19
   (":method", "POST"),  -- 20
   (":method", "PUT"),  -- 21
   (":scheme", "http"),  -- 22
   (":scheme", "https"),  -- 23
   (":status", "103"),  -- 24
   (":status", "200"),  -- 25
   (":status", "304"),  -- 26
   (":status", "404"),  -- 27
   (":status", "503"),  -- 28
   ("accept", "*/*"),  -- 29
   ("accept", "application/dns-message"),  -- 30
   ("accept-encoding", "gzip, deflate, br"),  -- 31
   ("accept-ranges", "bytes"),  -- 32
   ("access-control-allow-headers", "cache-control"),  -- 33
   ("access-control-allow-headers", "content-type"),  -- 34
   ("access-control-allow-origin", "*"),  -- 35
   ("cache-control", "max-age=0"),  -- 36
   ("cache-control", "max-age=2592000"),  -- 37
   ("cache-control", "max-age=604800"),  -- 38
   ("cache-control", "no-cache"),  -- 39
   ("cache-control", "no-store"),  -- 40
   ("cache-control", "public, max-age=31536000"),  -- 41
   ("content-encoding", "br"),  -- 42
   ("content-encoding", "gzip"),  -- 43
   ("content-type", "application/dns-message"),  -- 44
   ("content-type", "application/javascript"),  -- 45
   ("content-type", "application/json"),  -- 46
   ("content-type", "application/x-www-form-urlencoded"),  -- 47
   ("content-type", "image/gif"),  -- 48
   ("content-type", "image/jpeg"),  -- 49
   ("content-type", "image/png"),  -- 50
   ("content-type", "text/css"),  -- 51
   ("content-type", "text/html; charset=utf-8"),  -- 52
   ("content-type", "text/plain"),  -- 53
   ("content-type", "text/plain;charset=utf-8"),  -- 54
   ("range", "bytes=0-"),  -- 55
   ("strict-transport-security", "max-age=31536000"),  -- 56
   ("strict-transport-security", "max-age=31536000; includesubdomains"),  -- 57
   ("strict-transport-security", "max-age=31536000; includesubdomains; preload"),  -- 58
   ("vary", "accept-encoding"),  -- 59
   ("vary", "origin"),  -- 60
   ("x-content-type-options", "nosniff"),  -- 61
   ("x-xss-protection", "1; mode=block"),  -- 62
   (":status", "100"),  -- 63
   (":status", "204"),  -- 64
   (":status", "206"),  -- 65
   (":status", "302"),  -- 66
   (":status", "400"),  -- 67
   (":status", "403"),  -- 68
   (":status", "421"),  -- 69
   (":status", "425"),  -- 70
   (":status", "500"),  -- 71
   ("accept-language", ""),  -- 72
   ("access-control-allow-credentials", "FALSE"),  -- 73
   ("access-control-allow-credentials", "TRUE"),  -- 74
   ("access-control-allow-headers", "*"),  -- 75
   ("access-control-allow-methods", "get"),  -- 76
   ("access-control-allow-methods", "get, post, options"),  -- 77
   ("access-control-allow-methods", "options"),  -- 78
   ("access-control-expose-headers", "content-length"),  -- 79
   ("access-control-request-headers", "content-type"),  -- 80
   ("access-control-request-method", "get"),  -- 81
   ("access-control-request-method", "post"),  -- 82
   ("alt-svc", "clear"),  -- 83
   ("authorization", ""),  -- 84
   ("content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"),  -- 85
   ("early-data", "1"),  -- 86
   ("expect-ct", ""),  -- 87
   ("forwarded", ""),  -- 88
   ("if-range", ""),  -- 89
   ("origin", ""),  -- 90
   ("purpose", "prefetch"),  -- 91
   ("server", ""),  -- 92
   ("timing-allow-origin", "*"),  -- 93
   ("upgrade-insecure-requests", "1"),  -- 94
   ("user-agent", ""),  -- 95
   ("x-forwarded-for", ""),  -- 96
   ("x-frame-options", "deny"),  -- 97
   ("x-frame-options", "sameorigin")]  -- 98

/-- The static table's entries as octets. -/
def staticHeaders : List Header :=
  staticTable.map fun e => ⟨e.1.toUTF8.toList, e.2.toUTF8.toList⟩

/-- §4.3.2: the name of static entry `i`; `none` past the table, an invalid index, which §3.1
makes a connection error. -/
def staticName (i : Nat) : Option (List UInt8) := staticHeaders[i]?.map (·.name)

/-- A decoded encoder instruction. -/
inductive EncInstr where
  | setCapacity (c : Nat)
  | insertStatic (index : Nat) (value : List UInt8)
  | insertDynamic (rel : Nat) (value : List UInt8)
  | insertLiteral (name value : List UInt8)
  | duplicate (rel : Nat)

/-- §4.3: the decoder's table after one encoder instruction; `none` is a connection error. A
static name reference reads Appendix A through `staticName`. -/
def encStep (maxCap : Nat) (t : QTable) : EncInstr → Option QTable
  | .setCapacity c => qsetCapacity maxCap c t
  | .insertStatic i v => (staticName i).bind fun n => qinsert t ⟨n, v⟩
  | .insertDynamic r v => (encoderRef t r).bind fun e => qinsert t ⟨e.name, v⟩
  | .insertLiteral n v => qinsert t ⟨n, v⟩
  | .duplicate r => (encoderRef t r).bind fun e => qinsert t e

/-- §4.4.3: Insert Count Increment; zero, or a Known Received Count beyond the inserts sent, is
a connection error. -/
def insertCountInc (inserts krc inc : Nat) : Option Nat :=
  if inc = 0 ∨ inserts < krc + inc then none else some (krc + inc)

/-- §2.1.4, §4.4.1: Section Acknowledgment for `stream`. `outstanding` lists, per stream, the
Required Insert Counts of its unacknowledged sections with dynamic references, oldest first.
A stream with none is a connection error; otherwise the oldest is acknowledged and the Known
Received Count becomes at least its Required Insert Count. -/
def sectionAck (outstanding : Nat → List Nat) (krc stream : Nat) : Option ((Nat → List Nat) × Nat) :=
  match outstanding stream with
  | [] => none
  | r :: rs => some (fun s => if s = stream then rs else outstanding s, max krc r)

/-- §2.2.1: a field section whose Required Insert Count exceeds the insert count blocks its
stream; exceeding SETTINGS_QPACK_BLOCKED_STREAMS is a connection error. `blocked` counts blocked
field sections, which is the number of blocked streams when each blocked stream has one queued
section; stream identity is not modeled. -/
def admitSection (maxBlocked blocked ric inserts : Nat) : Option Nat :=
  if ric ≤ inserts then some blocked
  else if blocked + 1 ≤ maxBlocked then some (blocked + 1) else none

end Spec

end ProxygenH3
