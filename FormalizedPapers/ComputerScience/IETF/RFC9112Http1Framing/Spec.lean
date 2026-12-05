/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9112Http1Framing.Bytes

/-!
# RFC 9112 message framing

Section 6.3 of RFC 9112 fixes, in order of precedence, how the length of an HTTP/1.1 message
body is determined. This module states that decision over the field section as RFC 9112
section 5.1 extracts it, together with the field-line checks that come before it (section 5.1:
whitespace between a field name and its colon in a request; RFC 9110 section 5.5: CR, LF or NUL
in a field value), the closing obligations of section 6.1 and of RFC 9931 section 8 (which
updates RFC 9112 for rejected CONNECT requests), the `Content-Length` syntax of RFC 9110
section 8.6, and the serialization of valid field lines.

`PermittedFraming` is a relation, not a function. Where the RFCs let a recipient either accept or
reject (a same-valued `Content-Length` list), acceptance is admitted; rejection is always
available to a recipient and is not modelled here. Where RFC 9110 section 5.5 lets a recipient
repair a field value before processing (replacing each CR, LF or NUL with SP), the relation
describes the unrepaired field section, for which it admits no framing; a recipient that repairs
applies the relation to the repaired section.
-/

set_option autoImplicit false

namespace Rfc9112

/-- A field line after RFC 9112 section 5.1 extraction: the value carries no surrounding OWS. -/
structure Field where
  /-- The field name. -/
  name : Bytes
  /-- The field value. -/
  value : Bytes
deriving DecidableEq, Repr

/-- The request methods RFC 9112 section 6.3 distinguishes. -/
inductive Method where
  | head
  | connect
  | other
deriving DecidableEq, Repr

/-- Who sent the message; a response records the method of the request it answers. -/
inductive Role where
  | request (method : Method)
  | response (requestMethod : Method) (status : Nat)
deriving DecidableEq, Repr

/-- Start-line facts that the framing rules consult. -/
structure Ctx where
  /-- Request or response, with the method and status. -/
  role : Role
  /-- The HTTP version from the start line. -/
  version : Nat × Nat := (1, 1)
  /-- For a response, the HTTP version of the request it answers, which can differ from `version`
  (RFC 9112 section 2.3: "A server MAY send an HTTP/1.0 response to an HTTP/1.1 request" in some
  cases). Unused for a request. -/
  requestVersion : Nat × Nat := (1, 1)
  /-- RFC 9931 section 8, for a response to CONNECT: whether the proxy knows that the client
  waits for a 2xx response before forwarding TCP payload data, which lets it keep the connection
  after rejecting the request. -/
  connectClientWaits : Bool := false
deriving DecidableEq, Repr

/-- `true` for requests. -/
def Ctx.isRequest (ctx : Ctx) : Bool :=
  match ctx.role with
  | .request _ => true
  | .response _ _ => false

/-- How the message body is delimited (RFC 9112 section 6.3). -/
inductive Framing where
  /-- Items 1, 2 and 7: the message ends at the empty line after the header section. -/
  | noBody
  /-- Item 6: exactly `n` octets of body. -/
  | length (n : Nat)
  /-- Item 4: the chunked coding delimits the body. -/
  | chunked
  /-- Items 4 (responses) and 8: the body runs until the server closes the connection. -/
  | untilClose
deriving DecidableEq, Repr

/-- `content-length`, lowercase. -/
def contentLengthName : Bytes :=
  [0x63, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x6c, 0x65, 0x6e, 0x67, 0x74, 0x68]

/-- `transfer-encoding`, lowercase. -/
def transferEncodingName : Bytes :=
  [0x74, 0x72, 0x61, 0x6e, 0x73, 0x66, 0x65, 0x72, 0x2d, 0x65, 0x6e, 0x63, 0x6f, 0x64, 0x69, 0x6e,
   0x67]

/-- `upgrade`, lowercase. -/
def upgradeName : Bytes := [0x75, 0x70, 0x67, 0x72, 0x61, 0x64, 0x65]

/-- `chunked`, lowercase (RFC 9112 section 7.1). -/
def chunkedName : Bytes := [0x63, 0x68, 0x75, 0x6e, 0x6b, 0x65, 0x64]

/-- The literals spell what they say. -/
theorem names_spelled :
    contentLengthName = octets "content-length" ∧ transferEncodingName = octets "transfer-encoding" ∧
      upgradeName = octets "upgrade" ∧ chunkedName = octets "chunked" := by
  decide +kernel

/-- Values of every field line with the given name (names are case-insensitive). -/
def valuesOf (fs : List Field) (name : Bytes) : List Bytes :=
  (fs.filter (fun f => eqFold f.name name)).map Field.value

/-- The field value of several lines with one name, combined in order with commas (RFC 9110
section 5.3). -/
def combine : List Bytes → Bytes
  | [] => []
  | [v] => v
  | v :: w :: ws => v ++ 0x2c :: combine (w :: ws)

/-- `combine` through core's `List.intercalate`, whose compiled form (`List.intercalateTR`) is
tail-recursive, so combining many field lines with one name needs no deep stack. -/
def combineTR (vals : List Bytes) : Bytes := [0x2c].intercalate vals

/-- `combine` and `combineTR` agree, so compiled code runs the tail-recursive form. -/
@[csimp] theorem combine_eq_combineTR : @combine = @combineTR := by
  funext vals
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => simp [combine, combineTR]
    | cons w ws =>
      simp only [combine, combineTR] at ih ⊢
      rw [ih, List.intercalate_cons_cons]
      simp

/-- Where a scan of a field value stands with respect to quoted strings (RFC 9110 section 5.6.4). -/
inductive QState where
  | plain
  | quoted
  | escaped
deriving DecidableEq, Repr

/-- Split a field value at the separator octets `sep` that lie outside quoted strings (RFC 9110
section 5.6.4): a separator inside a quoted string, including one right after a backslash, does
not split. One pass, with the current piece and the finished pieces accumulated in reverse. -/
def splitOutside (sep : UInt8) (v : Bytes) : List Bytes := go v .plain [] []
where
  /-- Scan from a quoting state, with the current piece and the finished pieces, both reversed. -/
  go : Bytes → QState → Bytes → List Bytes → List Bytes
    | [], _, cur, acc => (cur.reverse :: acc).reverse
    | b :: bs, .escaped, cur, acc => go bs .quoted (b :: cur) acc
    | b :: bs, .quoted, cur, acc =>
      go bs (if decide (b = 0x5c) then .escaped else if decide (b = 0x22) then .plain else .quoted)
        (b :: cur) acc
    | b :: bs, .plain, cur, acc =>
      if decide (b = sep) then go bs .plain [] (cur.reverse :: acc)
      else go bs (if decide (b = 0x22) then .quoted else .plain) (b :: cur) acc

/-- Split a field value at the commas that separate list members (RFC 9110 section 5.6.1). -/
def splitList (v : Bytes) : List Bytes := splitOutside 0x2c v

/-- Members of the combined field value (RFC 9110 sections 5.3 and 5.6.1), OWS-trimmed; empty
members are ignored. -/
def members (vals : List Bytes) : List Bytes :=
  ((splitList (combine vals)).map trimOWS).filter (fun m => !m.isEmpty)

/-- Whether a `Content-Length` field line is present. -/
def hasCL (fs : List Field) : Bool := !(valuesOf fs contentLengthName).isEmpty

/-- Whether a `Transfer-Encoding` field line is present. -/
def hasTE (fs : List Field) : Bool := !(valuesOf fs transferEncodingName).isEmpty

/-- Transfer codings in the order they were applied (RFC 9112 section 6.1). -/
def teCodings (fs : List Field) : List Bytes := members (valuesOf fs transferEncodingName)

/-- `token = 1*tchar` (RFC 9110 section 5.6.2); a field name is a token (section 5.1). -/
def validName (n : Bytes) : Bool := !n.isEmpty && n.all isTchar

/-- The body of a quoted string after its opening DQUOTE: `*( qdtext / quoted-pair ) DQUOTE`
(RFC 9110 section 5.6.4), where `qdtext` is HTAB, SP or a `field-vchar` other than DQUOTE and
backslash, and `quoted-pair` is a backslash followed by HTAB, SP or a `field-vchar`. -/
def quotedBody : Bytes → Bool
  | [] => false
  | b :: bs =>
    if decide (b = 0x22) then bs.isEmpty
    else if decide (b = 0x5c) then
      match bs with
      | c :: cs => (decide (c = HT) || decide (c = SP) || isFieldVchar c) && quotedBody cs
      | [] => false
    else (decide (b = HT) || decide (b = SP) || isFieldVchar b) && quotedBody bs

/-- `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE` (RFC 9110 section 5.6.4). -/
def isQuotedString : Bytes → Bool
  | 0x22 :: bs => quotedBody bs
  | _ => false

/-- `transfer-parameter = token BWS "=" BWS ( token / quoted-string )` (RFC 9110 section
10.1.4; `BWS` is `OWS`), for a piece with no surrounding whitespace. -/
def validParam (p : Bytes) : Bool :=
  let name := p.takeWhile (fun b => !decide (b = 0x3d))
  match p.drop name.length with
  | _ :: v =>
    let v := trimOWS v
    validName (trimOWS name) && (validName v || isQuotedString v)
  | [] => false

/-- `transfer-coding = token *( OWS ";" OWS transfer-parameter )` (RFC 9110 section 10.1.4),
for a list member with no surrounding whitespace. -/
def validCoding (m : Bytes) : Bool :=
  match splitOutside 0x3b m with
  | n :: ps => validName (trimOWS n) && ps.all (fun q => validParam (trimOWS q))
  | [] => false

/-- The coding name of a `transfer-coding` member, without its parameters (RFC 9110 section
10.1.4). -/
def codingName (m : Bytes) : Bytes := trimOWS (m.takeWhile (fun b => !decide (b = 0x3b)))

/-- Whether a member is a well-formed `transfer-coding` naming the chunked coding. A member
that is not a well-formed `transfer-coding` names no coding this recipient recognizes, so a list
containing it does not end in chunked (`chunkedFinal`); rejecting it is always allowed too.
RFC 9112 section 7.1 says parameters on `chunked` SHOULD be treated as an error, so a recipient
may also accept them, as here. -/
def isChunkedCoding (m : Bytes) : Bool := validCoding m && eqFold (codingName m) chunkedName

/-- Section 6.3 item 4: chunked is the final transfer coding. The field value must be a
`#transfer-coding` list (RFC 9112 section 6.1): every member is a well-formed `transfer-coding`
and the last one names chunked. A list with a malformed member, final or not, ends in no coding
this recipient recognizes, so item 4's other branch applies (rejection for a request, reading
until close for a response); rejecting is always allowed too. -/
def chunkedFinal (fs : List Field) : Bool :=
  let cs := teCodings fs
  cs.all validCoding &&
    match cs.getLast? with
    | some c => isChunkedCoding c
    | none => false

/-- How the `Content-Length` lines of a message classify (RFC 9112 section 6.3 item 5,
RFC 9110 section 8.6). -/
inductive CLStatus where
  | absent
  /-- One field line whose whole value is `1*DIGIT`. -/
  | valid (n : Nat)
  /-- A list (one line with commas, or several lines) whose members are all `1*DIGIT` with one
  decimal value: RFC 9110 lets the recipient reject it or use the value. -/
  | sameList (n : Nat)
  | invalid
deriving DecidableEq, Repr

/-- Classify the `Content-Length` lines. -/
def clStatus (fs : List Field) : CLStatus :=
  match valuesOf fs contentLengthName with
  | [] => .absent
  | [v] => if isDigits v then .valid (decimal v) else listStatus [v]
  | vs => listStatus vs
where
  /-- Classify a list of values: one decimal value repeated, or invalid. The first member's
  value is computed once, so the work is linear in the members' total length. -/
  listStatus (vs : List Bytes) : CLStatus :=
    match members vs with
    | [] => .invalid
    | m :: ms =>
      let value := decimal m
      if (m :: ms).all isDigits && ms.all (fun x => decide (decimal x = value)) then
        .sameList value
      else .invalid

/-- The direct reading of `clStatus.listStatus`, recomputing the first member's value for every
comparison. -/
def listStatusNaive (vs : List Bytes) : CLStatus :=
  match members vs with
  | [] => .invalid
  | m :: ms =>
    if (m :: ms).all isDigits && ms.all (fun x => decide (decimal x = decimal m)) then
      .sameList (decimal m)
    else .invalid

/-- Computing the first member's value once does not change the classification. -/
theorem listStatus_eq_naive (vs : List Bytes) : clStatus.listStatus vs = listStatusNaive vs := by
  unfold clStatus.listStatus listStatusNaive
  rfl

/-- Section 6.3 items 1 and 2: responses whose message ends at the empty line after the header
section, whatever the header fields say. Item 1: every response to HEAD and every 1xx, 204 and
304 response. Item 2: every 2xx response to CONNECT. Both have no message body; what happens to
the connection afterwards is `connectionAfter`, separate from the body framing. -/
def headerIndependent (ctx : Ctx) : Option Framing :=
  match ctx.role with
  | .request _ => none
  | .response m s =>
    if m = .head ∨ (100 ≤ s ∧ s ≤ 199) ∨ s = 204 ∨ s = 304 ∨ (m = .connect ∧ 200 ≤ s ∧ s ≤ 299)
    then some .noBody
    else none

/-- What the connection carries after a message's header section, independent of how its body is
delimited. -/
inductive ConnectionMode where
  /-- HTTP/1.1 messages continue (or the connection closes, per section 9). -/
  | http
  /-- Section 6.3 item 2 and RFC 9110 section 9.3.6: any 2xx response to CONNECT makes the
  connection a tunnel immediately after the header section, a 204 included. -/
  | tunnel
  /-- RFC 9110 section 15.2.2: after a 101 (Switching Protocols) response the connection carries
  the protocol the response names; that protocol is outside this specification. -/
  | switched
deriving DecidableEq, Repr

/-- The connection mode after the header section of a message. -/
def connectionAfter (ctx : Ctx) : ConnectionMode :=
  match ctx.role with
  | .request _ => .http
  | .response m s =>
    if m = .connect ∧ 200 ≤ s ∧ s ≤ 299 then .tunnel
    else if s = 101 then .switched
    else .http

/-- RFC 9112 section 5.1: whitespace between a field name and its colon, which extraction leaves
at the end of the name. -/
def wsBeforeColon (f : Field) : Bool := f.name.getLast?.any isOWS

/-- CR, LF or NUL, which RFC 9110 section 5.5 makes invalid in a field value. -/
def isCRLFNul (b : UInt8) : Bool := decide (b = CR) || decide (b = LF) || decide (b = 0)

/-- Field lines that are refused before any framing is chosen. RFC 9112 section 5.1: a server
MUST reject a request with whitespace between a field name and its colon. RFC 9110 section 5.5: a
recipient of CR, LF or NUL within a field value MUST reject the message or replace each of those
octets with SP before further processing (RFC 9112 section 2.2 says the same of a bare CR). -/
def fieldsRefused (ctx : Ctx) (fs : List Field) : Bool :=
  (ctx.isRequest && fs.any wsBeforeColon) || fs.any (fun f => f.value.any isCRLFNul)

/-- The framing RFC 9112 section 6.3 permits for an accepted message, as a relation; at most one
framing is permitted (`permitted_unique`). A `False` branch means the RFCs require rejection: a
refused field section (`fieldsRefused`, where for CR, LF or NUL the alternative is to repair the
value first) and items 4 and 5. A valid `Content-Length` of 0 is item 6, `length 0`. -/
def PermittedFraming (ctx : Ctx) (fs : List Field) (f : Framing) : Prop :=
  if fieldsRefused ctx fs then False
  else
    match headerIndependent ctx with
    | some g => f = g
    | none =>
      if hasTE fs then
        if chunkedFinal fs then f = .chunked
        else ctx.isRequest = false ∧ f = .untilClose
      else
        match clStatus fs with
        | .valid n => f = .length n
        | .sameList n => f = .length n
        | .invalid => False
        | .absent => f = if ctx.isRequest then .noBody else .untilClose

/-- `PermittedFraming` as a Boolean, so that concrete cases can be decided. -/
def permittedB (ctx : Ctx) (fs : List Field) (f : Framing) : Bool :=
  if fieldsRefused ctx fs then false
  else
    match headerIndependent ctx with
    | some g => decide (f = g)
    | none =>
      if hasTE fs then
        if chunkedFinal fs then decide (f = .chunked)
        else !ctx.isRequest && decide (f = .untilClose)
      else
        match clStatus fs with
        | .valid n => decide (f = .length n)
        | .sameList n => decide (f = .length n)
        | .invalid => false
        | .absent => decide (f = if ctx.isRequest then .noBody else .untilClose)

theorem permittedB_iff (ctx : Ctx) (fs : List Field) (f : Framing) :
    permittedB ctx fs f = true ↔ PermittedFraming ctx fs f := by
  unfold permittedB PermittedFraming
  split
  · simp
  · split
    · simp
    · split
      · split
        · simp
        · simp
      · split <;> simp

instance (ctx : Ctx) (fs : List Field) (f : Framing) : Decidable (PermittedFraming ctx fs f) :=
  decidable_of_iff _ (permittedB_iff ctx fs f)

/-- RFC 9931 section 8: a final response to CONNECT other than 2xx rejects the request. A status
outside 100..599 is invalid, and RFC 9110 section 15 says a client SHOULD process it as a 5xx, so
it counts as a rejection too; a 1xx is interim and rejects nothing. -/
def rejectsConnect (ctx : Ctx) : Bool :=
  match ctx.role with
  | .response .connect s => !(decide (100 ≤ s) && decide (s ≤ 299))
  | _ => false

/-- When the connection must close after the message. RFC 9112 section 6.1: a server after a
request carrying both `Content-Length` and `Transfer-Encoding`, and any recipient after an
HTTP/1.0 message carrying `Transfer-Encoding`. RFC 9931 section 8, whose requirements "apply only
to HTTP/1.1": a proxy after rejecting an HTTP/1.1 CONNECT request (`Ctx.requestVersion`, whatever
the response's own version), whatever the request's connection options, unless it knows the
client waits for a 2xx response (`Ctx.connectClientWaits`). -/
def mustClose (ctx : Ctx) (fs : List Field) : Bool :=
  (hasTE fs && (decide (ctx.version = (1, 0)) || (ctx.isRequest && hasCL fs))) ||
    (rejectsConnect ctx && decide (ctx.requestVersion = (1, 1)) && !ctx.connectClientWaits)

/-- An accepted message is handled as the RFCs allow: permitted framing, and no persistent
connection where section 6.1 or RFC 9931 section 8 demands a close (`mustClose`) or where the
body is delimited by closing the connection (section 6.3 items 4 and 8). -/
def Permitted (ctx : Ctx) (fs : List Field) (f : Framing) (keepAlive : Bool) : Prop :=
  PermittedFraming ctx fs f ∧ (mustClose ctx fs = true → keepAlive = false) ∧
    (f = .untilClose → keepAlive = false)

instance (ctx : Ctx) (fs : List Field) (f : Framing) (keepAlive : Bool) :
    Decidable (Permitted ctx fs f keepAlive) := by
  unfold Permitted; infer_instance

/-! ## Two framing readers (RFC 9112 section 11.2)

Request smuggling exploits recipients that delimit the same octets differently. The two
readers below are plausible recipients that differ in exactly the choices smuggling attacks
probe: which header wins, which duplicate `Content-Length` line counts, and whether a
non-final `chunked` coding is honoured. `None` means the reader rejects the message. Only the
section 6.3 reader applies `fieldsRefused`. -/

/-- Framing from one `Content-Length` value. -/
def clValueFraming (v : Bytes) : Option Framing :=
  if isDigits v then some (.length (decimal v)) else none

/-- Framing from the `Transfer-Encoding` lines, given a chunkedness test. -/
def teFraming (ctx : Ctx) (isChunked : Bool) : Option Framing :=
  if isChunked then some .chunked
  else if ctx.isRequest then none else some .untilClose

/-- The octets a framing delimits do not distinguish `length 0` from `noBody`. -/
def Framing.boundary : Framing → Framing
  | .length 0 => .noBody
  | f => f

/-- Framing when neither header is present (items 7 and 8). -/
def defaultFraming (ctx : Ctx) : Framing := if ctx.isRequest then .noBody else .untilClose

/-- Prefers `Content-Length`, uses its first line, and treats `Transfer-Encoding` as chunked
when any coding is `chunked`. -/
def clPreferring (ctx : Ctx) (fs : List Field) : Option Framing :=
  match headerIndependent ctx with
  | some g => some g
  | none =>
    match valuesOf fs contentLengthName with
    | v :: _ => clValueFraming v
    | [] =>
      if hasTE fs then teFraming ctx ((teCodings fs).any isChunkedCoding)
      else some (defaultFraming ctx)

/-- Refuses what `fieldsRefused` refuses, then follows RFC 9112 section 6.3 precedence, with the
last `Content-Length` line winning. -/
def tePreferring (ctx : Ctx) (fs : List Field) : Option Framing :=
  if fieldsRefused ctx fs then none
  else
    match headerIndependent ctx with
    | some g => some g
    | none =>
      if hasTE fs then teFraming ctx (chunkedFinal fs)
      else
        match (valuesOf fs contentLengthName).getLast? with
        | some v => clValueFraming v
        | none => some (defaultFraming ctx)

/-! ## Serialization of valid field lines -/

/-- A field value matches `field-value` (RFC 9110 section 5.5): no CR, LF or other controls,
no leading or trailing whitespace. -/
def validValue (v : Bytes) : Bool :=
  v.all (fun b => isFieldVchar b || isOWS b) && (v.head?.all isFieldVchar) &&
    (v.getLast?.all isFieldVchar)

/-- A field line that may be sent: its name is a `token` (RFC 9110 section 5.1) and its value a
`field-value` (section 5.5). -/
def Field.valid (f : Field) : Bool := validName f.name && validValue f.value

/-- The text of a field line before its CRLF: `field-name ":" SP field-value` (RFC 9112
section 5). -/
def fieldText (f : Field) : Bytes := f.name ++ [0x3a, SP] ++ f.value

/-- A valid field line and its CRLF, or `none` for an invalid one, so a name or value containing
CR or LF never reaches the output (`serializeFields_lines`). -/
def serializeField (f : Field) : Option Bytes :=
  if f.valid then some (fieldText f ++ [CR, LF]) else none

/-- A field section followed by the empty line that ends it (RFC 9112 section 2.1), or `none`
when some field line is invalid. -/
def serializeFields (fs : List Field) : Option Bytes :=
  if fs.all Field.valid then some (fs.flatMap (fun f => fieldText f ++ [CR, LF]) ++ [CR, LF])
  else none

end Rfc9112
