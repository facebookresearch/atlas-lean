/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax
import FormalizedPapers.ComputerScience.IETF.RFC5545ICalendar.Bytes

/-!
# RFC 7033 WebFinger and RFC 7565 `acct` URIs

The query side of WebFinger once a request reaches `/.well-known/webfinger` (§4): the
`resource` parameter, the `rel` filter, and the JRD. The `acct` URI grammar is the one RFC 7565
registers in §7 under "URI Scheme Syntax" (§4: "The syntax of the 'acct' URI scheme is defined under
Section 7 of this document."). The RFC 3986 syntax it borrows (character classes, `host`,
percent-encoding, URI validity, case and percent-encoding normalization) is the `RFC3986Uri`
development's.

RFC 7565 erratum 7998 would let `userpart` start with a percent-encoded octet;
it is Reported, not Verified, so the grammar here is the published one (COVERAGE.md).
-/

namespace Rfc7033.Webfinger

open Rfc5545
open scoped Rfc5545

/-- RFC 7565 §7, verbatim: "The 'acct' URI syntax is defined here in Augmented Backus-Naur Form
(ABNF) [RFC5234], borrowing the 'host', 'pct-encoded', 'sub-delims', and 'unreserved' rules from
[RFC3986]", with
`userpart = unreserved / sub-delims 0*( unreserved / pct-encoded / sub-delims )`.
RFC 5234 §3.10 binds concatenation tighter than alternation, which would make a user part that
starts with an `unreserved` octet exactly one octet long and reject RFC 7565 §4's own
`acct:foobar@status.example.net`; the rule is read as
`( unreserved / sub-delims ) 0*( unreserved / pct-encoded / sub-delims )`: the first octet is not
percent-encoded, and every later `%` begins a `pct-encoded` triplet. -/
def isUserpart (s : List UInt8) : Bool :=
  match s with
  | [] => false
  | c :: rest =>
    (Rfc3986Uri.isUnreserved c || Rfc3986Uri.isSubDelim c) &&
      rest.all (fun b => Rfc3986Uri.isUnreserved b || Rfc3986Uri.isSubDelim b || b == 0x25) &&
      (Rfc3986Uri.Pct.decode rest).isSome

/-- Whether a resource names the `acct` scheme, whose grammar this development formalizes, so a
parse failure under it is a malformed resource rather than an unsupported target. The scheme is
case-insensitive (RFC 3986 §3.1). -/
def hasAcctScheme (s : List UInt8) : Bool := Rfc3986Uri.lowerAscii (s.take 5) == octets "acct:"

/-- Whether a resource is an RFC 3986 §3 `URI`: a valid URI-reference with a scheme. -/
def isUri (s : List UInt8) : Bool :=
  Rfc3986Uri.validUriReference s && (Rfc3986Uri.split s).scheme.isSome

/-- An `acct` URI, RFC 7565 §7's `acctURI = "acct" ":" userpart "@" host`, split into its user part
(`isUserpart`) and host, or `none` when the string is not one. The scheme is matched without case
(RFC 3986 §3.1). The host is RFC 3986's, which RFC 7565 §7 borrows whole; §3.2.2, verbatim:

> The host subcomponent of authority is identified by an IP literal encapsulated within square
> brackets, an IPv4 address in dotted-decimal form, or a registered name.  The host subcomponent
> is case-insensitive.

with `host = IP-literal / IPv4address / reg-name`, decided by `Rfc3986Uri.validHost`. Every
alternative is an account host, the empty `reg-name` included, so the alternative §3.2.2's
"first-match-wins" rule picks (`Rfc3986Uri.hostKind`) does not change whether a string parses. With
an IP-literal host the string is no RFC 3986 URI, which `respond` checks separately (`isUri`).

The parts come back normalized for comparison, which RFC 7565 §4 prescribes, verbatim:

> If an application needs to compare two 'acct' URIs (e.g., for purposes of authentication and
> authorization), it MUST do so using case normalization and percent-encoding normalization as
> specified in Sections 6.2.2.1 and 6.2.2.2 of [RFC3986].

Both parts have their percent-encoded unreserved octets decoded and the hex digits of their other
triplets upper-cased (`Rfc3986Uri.Pct.normalize`); the host, being case-insensitive, also has its
letters lower-cased (`Rfc3986Uri.Pct.normalizeHost`), while the user part keeps the case of its
letters. -/
def parseAcct (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  match splitLimit2 colon s with
  | [scheme, rest] =>
    if Rfc3986Uri.lowerAscii scheme != octets "acct" then none
    else
      -- The host is everything after the last "@"; the user part precedes it.
      let parts := splitBy 0x40 rest
      match parts with
      | [] => none
      | [_] => none
      | _ =>
        let host := parts.getLast!
        let user := List.intercalate [0x40] parts.dropLast
        if isUserpart user && Rfc3986Uri.validHost host then
          some (Rfc3986Uri.Pct.normalize user, Rfc3986Uri.Pct.normalizeHost host)
        else none
  | _ => none

/-- One link relation object of a JRD (§4.4.4). Its members are octet strings that this development
does not check: §4.4.4.1 makes `rel` "a string that is either a URI or a registered relation type",
§4.4.4.3 makes `href` "a string that contains a URI", and §4.4.4.2 makes `type` "a string that
indicates the media type" of the target. `respond` passes on the objects its `known` argument
supplies, so these constraints are a precondition on `known` (COVERAGE.md). -/
structure Link where
  /-- `rel`. -/
  rel : List UInt8
  /-- `href` (§4.4.4.3), optional. -/
  href : Option (List UInt8) := none
  /-- `type` (§4.4.4.2), optional. -/
  type : Option (List UInt8) := none
deriving DecidableEq, Repr

/-- A JSON Resource Descriptor (§4.4). -/
structure Jrd where
  /-- `subject`. -/
  subject : List UInt8
  /-- `links`. -/
  links : List Link
deriving DecidableEq, Repr

/-- What a WebFinger resource answers (§4.2): a bad or missing `resource` is a client error, an
unknown one is not found, and otherwise a JRD. -/
inductive Response where
  /-- 400: the `resource` parameter is absent or malformed. -/
  | badRequest
  /-- 404: no information for this query target. -/
  | notFound
  /-- 200 with a JRD. -/
  | jrd (body : Jrd)
deriving DecidableEq, Repr

/-- §4.3: when `rel` parameters are given and the resource supports them, only matching link
relation objects are returned, so the `links` array is empty when none matches; everything else in
the JRD stays. Relation types match as octet strings. For URI relation types that is §4.4.4.1's
rule, verbatim: "URI link relation type values are compared using the "Simple String Comparison"
algorithm of Section 6.2.1 of RFC 3986." (it is used rather than RFC 5988 §4.2's case-insensitive
comparison of extension relation types). RFC 5988 §4.1, which §4.4.4.1 cites, compares registered
relation type names "character-by-character in a case-insensitive fashion", but its rule
`reg-rel-type = LOALPHA *( LOALPHA | DIGIT | "." | "-" )` makes them lower case, so on conforming
values octet equality is that comparison too. -/
def applyRel (rels : List (List UInt8)) (j : Jrd) : Jrd :=
  if rels.isEmpty then j
  else { j with links := j.links.filter (fun l => rels.contains l.rel) }

/-- §4.1, §4.2 and §4.5 for an account resource served by one host. `resources` holds the values of
the `resource` parameters in the query, in order, and `rels` those of the `rel` parameters.
§4.1: "The query component MUST contain a "resource" parameter"; §4.2: the query component "MUST
include the "resource" parameter exactly once", and "If the "resource" parameter is absent or
malformed, the WebFinger resource MUST indicate that the request is bad". No `resource` is a bad
request, and this development treats a repeated one as malformed too.

§4.1: "The "resource" parameter MUST contain the query target (URI)", so a resource that is no
RFC 3986 URI (`isUri`) is malformed, whatever its scheme. That includes an `acct` string whose host
is an IP literal: `parseAcct` accepts it under RFC 7565 §7's grammar, but an `acct` URI has no
authority, and RFC 3986 §3.2.2 says of the brackets around an IP literal that "This is the only
place where square bracket characters are allowed in the URI syntax" (§3.1 also has a scheme's
syntax stay within `absolute-URI`). A malformed `acct` URI is a bad request too. A URI of another
scheme is a target this account resource has no information for, so it is not found (§4.5:
"WebFinger is neutral regarding the scheme of such a URI").

An `acct` URI is compared in normal form (RFC 7565 §4): its normalized host (`parseAcct`) against
the served `host` normalized the same way (`Rfc3986Uri.Pct.normalizeHost`), and its normalized user
part is what `known` is asked about. A target for another host or an unknown account is not found;
otherwise the answer is a JRD whose subject is the normalized query target, a canonical form §4.4.1
allows (the subject MAY differ from `resource`), and whose links are the link relation objects
`known` supplies, filtered by `rel` (`applyRel`). Those objects are not checked here: that each
`rel` is a URI or a registered relation type (§4.4.4.1), each `href` a URI (§4.4.4.3) and each
`type` a media type (§4.4.4.2) is a precondition on `known`. Nor are the `rel` parameters, which
§4.1 says "MUST contain encoded link relation types": a value that names no link relation object
leaves the `links` array empty (§4.3). -/
def respond (known : List UInt8 → Option (List Link)) (host : List UInt8)
    (resources : List (List UInt8)) (rels : List (List UInt8)) : Response :=
  match resources with
  | [r] =>
    if !isUri r then Response.badRequest
    else
      match parseAcct r with
      | none => if hasAcctScheme r then Response.badRequest else Response.notFound
      | some (user, h) =>
        if h != Rfc3986Uri.Pct.normalizeHost host then Response.notFound
        else
          match known user with
          | none => Response.notFound
          | some links =>
            Response.jrd (applyRel rels ⟨octets "acct:" ++ user ++ [0x40] ++ h, links⟩)
  | _ => Response.badRequest

end Rfc7033.Webfinger
