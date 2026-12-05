/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7033Webfinger.Spec

/-!
# Tests: RFC examples and boundaries

Every check is `decide +kernel`, so the kernel re-runs it.
-/

namespace Rfc7033Test

open Rfc5545
open scoped Rfc5545

section Webfinger
open Rfc7033.Webfinger

/-- RFC 7565 §4's `acct` URIs, among them one whose user part holds a percent-encoded at-sign. -/
example : parseAcct (octets "acct:foobar@status.example.net") =
    some (octets "foobar", octets "status.example.net") := by decide +kernel
example : parseAcct (octets "acct:juliet%40capulet.example@shoppingsite.example") =
    some (octets "juliet%40capulet.example", octets "shoppingsite.example") := by decide +kernel
example : parseAcct (octets "acct:bob@example.com") =
    some (octets "bob", octets "example.com") := by decide +kernel

/-- A percent-encoded reserved octet stays encoded, and a URI of another scheme is no `acct` URI. -/
example : parseAcct (octets "acct:user%2Fname@example.net") =
    some (octets "user%2Fname", octets "example.net") := by decide +kernel
example : parseAcct (octets "http://example.com/~bob") = none := by decide +kernel

/-- A scheme is case-insensitive (RFC 3986 §3.1). -/
example : parseAcct (octets "ACCT:bob@example.com") =
    some (octets "bob", octets "example.com") := by decide +kernel

/-- `userpart` boundaries: no leading `%`, every `%` begins a triplet, and the user part is not
empty. -/
example : parseAcct (octets "acct:%62ob@example.com") = none ∧
    parseAcct (octets "acct:bo%2@example.com") = none ∧
    parseAcct (octets "acct:@example.com") = none := by
  decide +kernel

/-- RFC 3986 §3.2.2's `host`, which RFC 7565 §7 borrows: an IPv4 address, an IPv6 literal (its hex
digits lower-cased), an IPvFuture literal, and registered names: `256.1.1.1`, which is no IPv4
address, and the empty name. -/
example : parseAcct (octets "acct:bob@192.0.2.1") = some (octets "bob", octets "192.0.2.1") ∧
    parseAcct (octets "acct:bob@[2001:DB8::1]") = some (octets "bob", octets "[2001:db8::1]") ∧
    parseAcct (octets "acct:bob@[v7.fe80::a+en1]") =
      some (octets "bob", octets "[v7.fe80::a+en1]") ∧
    parseAcct (octets "acct:bob@256.1.1.1") = some (octets "bob", octets "256.1.1.1") ∧
    parseAcct (octets "acct:bob@") = some (octets "bob", []) := by
  decide +kernel

/-- No `host`: an IPv6 address without brackets, an unclosed IP literal, an IPvFuture literal
without its `.`, a space, and a `%` that begins no triplet. -/
example : parseAcct (octets "acct:bob@::1") = none ∧ parseAcct (octets "acct:bob@[::1") = none ∧
    parseAcct (octets "acct:bob@[v7fe80]") = none ∧
    parseAcct (octets "acct:bob@exa mple.com") = none ∧
    parseAcct (octets "acct:bob@ex%2") = none := by
  decide +kernel

/-- RFC 7565 §4 compares `acct` URIs after RFC 3986 §6.2.2.1 case and §6.2.2.2 percent-encoding
normalization. `%65` encodes the unreserved `e`, so the host `%65xample.com` is `example.com`. The
host's letters outside triplets are lower-cased and the hex digits of its other triplets
upper-cased; the user part has its hex digits upper-cased and its unreserved triplets decoded, and
keeps the case of its letters. -/
example : parseAcct (octets "acct:bob@%65xample.com") =
    some (octets "bob", octets "example.com") := by decide +kernel
example : parseAcct (octets "acct:user%2fname@EX%c3%a4MPLE.com") =
    some (octets "user%2Fname", octets "ex%C3%A4mple.com") := by decide +kernel
example : parseAcct (octets "acct:B%6Fb@example.com") =
    some (octets "Bob", octets "example.com") := by decide +kernel

/-- The extension relation type of RFC 7033 §4.3's example for a profile page, a URI. -/
def relProfile : List UInt8 := octets "http://webfinger.example/rel/profile-page"

/-- The extension relation type of RFC 7033 §4.3's example for a business card, a URI. -/
def relCard : List UInt8 := octets "http://webfinger.example/rel/businesscard"

/-- RFC 7033 §4.3's example profile-page link relation object, without the optional `type`. -/
def profilePage : Link :=
  { rel := relProfile, href := some (octets "https://www.example.com/~bob/") }

/-- RFC 7033 §4.3's example business-card link relation object, here also with a `type`, the
vCard media type `text/vcard`. -/
def businessCard : Link :=
  { rel := relCard, href := some (octets "https://www.example.com/~bob/bob.vcf"),
    type := some (octets "text/vcard") }

/-- A server that knows one account, `bob`, with those two link relation objects; their `rel`s
are URIs, their `href`s URIs and the `type` a media type, as `respond`'s precondition on `known`
asks. -/
def known (u : List UInt8) : Option (List Link) :=
  if u = octets "bob" then some [profilePage, businessCard] else none

/-- §4.1 and §4.2: no `resource` is a bad request, and so is a repeated one (§4.2: the query carries
it exactly once); an unknown account is not found. -/
example : respond known (octets "example.com") [] [] = Response.badRequest := by decide +kernel
example : respond known (octets "example.com")
    [octets "acct:bob@example.com", octets "acct:bob@example.com"] [] = Response.badRequest := by
  decide +kernel
example : respond known (octets "example.com") [octets "acct:eve@example.com"] [] =
    Response.notFound := by decide +kernel

/-- A malformed `acct` URI is a bad request, whatever the case of its scheme, and so is a string
that is no RFC 3986 URI, even with a valid scheme (`x:%`: a bare `%` is no `pct-encoded`); a valid
URI of another scheme is not found. -/
example : respond known (octets "example.com") [octets "acct:@example.com"] [] =
    Response.badRequest ∧
    respond known (octets "example.com") [octets "ACCT:@example.com"] [] = Response.badRequest := by
  decide +kernel
example : respond known (octets "example.com") [octets "x:%"] [] = Response.badRequest := by
  decide +kernel
example : respond known (octets "example.com") [octets "http://example.com/bob"] [] =
    Response.notFound := by decide +kernel

/-- An `acct` string whose host is an IP literal parses under RFC 7565's grammar but is no RFC 3986
URI, since square brackets may appear only in an authority's host, so as a resource it is a bad
request (§4.1: the `resource` parameter contains a URI). With an IPv4 address or a registered name
as its host it is a URI. -/
example : isUri (octets "acct:bob@[::1]") = false ∧
    isUri (octets "acct:bob@[v7.fe80::a+en1]") = false ∧
    isUri (octets "acct:bob@192.0.2.1") = true ∧ isUri (octets "acct:bob@example.com") = true := by
  decide +kernel
example : respond known (octets "example.com") [octets "acct:bob@[::1]"] [] = Response.badRequest ∧
    respond known (octets "[::1]") [octets "acct:bob@[::1]"] [] = Response.badRequest := by
  decide +kernel

/-- An `acct` URI for another host is well formed, so it is not found rather than a bad request,
whether its host is an IPv4 address or a registered name, the empty one included. -/
example : respond known (octets "example.com") [octets "acct:bob@192.0.2.1"] [] =
      Response.notFound ∧
    respond known (octets "example.com") [octets "acct:bob@"] [] = Response.notFound := by
  decide +kernel

/-- RFC 7033 §4.3's example request, `rel` given twice with URI-valued link relation types, answered
with both link relation objects; without `rel` every link relation object is returned too. -/
example : respond known (octets "example.com") [octets "acct:bob@example.com"]
    [relProfile, relCard] =
    Response.jrd ⟨octets "acct:bob@example.com", [profilePage, businessCard]⟩ := by
  decide +kernel
example : respond known (octets "example.com") [octets "acct:bob@example.com"] [] =
    Response.jrd ⟨octets "acct:bob@example.com", [profilePage, businessCard]⟩ := by
  decide +kernel

/-- §4.3: `rel` keeps only the matching link relation objects, and when none matches the `links`
array is empty; the optional `type` may be absent (`profilePage`) or present (`businessCard`). -/
example : respond known (octets "example.com") [octets "acct:bob@example.com"] [relCard] =
    Response.jrd ⟨octets "acct:bob@example.com", [businessCard]⟩ := by
  decide +kernel
example : respond known (octets "example.com") [octets "acct:bob@example.com"]
    [octets "http://webfinger.example/rel/blog"] =
    Response.jrd ⟨octets "acct:bob@example.com", []⟩ := by
  decide +kernel

/-- The subject is the query target in normal form, a choice §4.4.1 permits (the subject MAY differ
from `resource`): here its host lower-cased, and its percent-encoded unreserved octet decoded. -/
example : respond known (octets "example.com") [octets "acct:bob@EXAMPLE.com"] [relProfile] =
    Response.jrd ⟨octets "acct:bob@example.com", [profilePage]⟩ := by decide +kernel
example : respond known (octets "example.com") [octets "acct:bob@%65xample.com"] [relProfile] =
    Response.jrd ⟨octets "acct:bob@example.com", [profilePage]⟩ := by decide +kernel

/-- The served host is normalized the same way (`%45XAMPLE.com` is `example.com`), and so is the
user part that `known` is asked about (`b%6Fb` is `bob`); a server whose host is an IPv4 address
answers for its accounts. -/
example : respond known (octets "%45XAMPLE.com") [octets "acct:b%6Fb@example.com"] [relProfile] =
    Response.jrd ⟨octets "acct:bob@example.com", [profilePage]⟩ := by decide +kernel
example : respond known (octets "192.0.2.1") [octets "acct:bob@192.0.2.1"] [relCard] =
    Response.jrd ⟨octets "acct:bob@192.0.2.1", [businessCard]⟩ := by decide +kernel

end Webfinger

end Rfc7033Test
