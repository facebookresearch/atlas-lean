/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9112Http1Framing.Readers

/-!
# Specification examples

RFC 9112 section 6.3 framing decisions, the field-line refusals of section 5.1 and RFC 9110
section 5.5, the closing obligations of section 6.1 and RFC 9931 section 8, the section 11.2
readers, the near misses of the input-validation table in COVERAGE.md, and the serialization of
valid field lines, on small field sections, checked by `decide +kernel`.
-/

set_option autoImplicit false

namespace Rfc9112.Examples

open Rfc9112

/-- A request with a method other than HEAD or CONNECT. -/
def req : Ctx := { role := .request .other }
/-- A response with status `st` to such a request. -/
def resp (st : Nat) : Ctx := { role := .response .other st }

/-- A field line from two string literals. -/
def field (n v : String) : Field := ⟨octets n, octets v⟩

/-- Item 1: a response to HEAD, a 1xx, 204 or 304 response ends at the empty line, whatever its
header fields say. -/
example : PermittedFraming { role := .response .head 200 } [field "Content-Length" "5"] .noBody ∧
    PermittedFraming (resp 204) [field "Transfer-Encoding" "chunked"] .noBody ∧
    PermittedFraming (resp 304) [field "Content-Length" "5"] .noBody ∧
    ¬ PermittedFraming (resp 304) [field "Content-Length" "5"] (.length 5) := by decide +kernel

/-- Items 1 and 2 describe the body; the connection mode is separate. A 2xx response to CONNECT
has no body and the connection becomes a tunnel, a 204 included (item 1 also covers it). A 101
response has no body and the connection switches protocols (RFC 9110 section 15.2.2). -/
example : PermittedFraming { role := .response .connect 200 } [field "Content-Length" "5"] .noBody ∧
    connectionAfter { role := .response .connect 200 } = .tunnel ∧
    PermittedFraming { role := .response .connect 204 } [] .noBody ∧
    connectionAfter { role := .response .connect 204 } = .tunnel ∧
    PermittedFraming (resp 101) [] .noBody ∧ connectionAfter (resp 101) = .switched ∧
    connectionAfter { role := .response .connect 407 } = .http ∧
    connectionAfter req = .http := by
  decide +kernel

/-- Item 3: `Transfer-Encoding` overrides `Content-Length`. -/
example : PermittedFraming req [field "Content-Length" "5", field "Transfer-Encoding" "chunked"]
      .chunked ∧
    ¬ PermittedFraming req [field "Content-Length" "5", field "Transfer-Encoding" "chunked"]
      (.length 5) := by decide +kernel

/-- Item 4: chunked must be the final coding; otherwise a response is read until close and a
request is rejected (no framing is permitted). Coding names are case-insensitive. -/
example : PermittedFraming req [field "Transfer-Encoding" "gzip, CHUNKED"] .chunked ∧
    PermittedFraming (resp 200) [field "Transfer-Encoding" "chunked, gzip"] .untilClose ∧
    (∀ f, ¬ PermittedFraming req [field "Transfer-Encoding" "chunked, gzip"] f) :=
  ⟨by decide +kernel, by decide +kernel,
    rejected_of_request_te _ _ (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)⟩

/-- Item 5: differing `Content-Length` values, or a non-numeric one, admit no framing; a list
of one repeated value may be read as that value (RFC 9110 section 8.6). -/
example : (∀ f, ¬ PermittedFraming req [field "Content-Length" "5, 6"] f) ∧
    (∀ f, ¬ PermittedFraming req [field "Content-Length" "5", field "Content-Length" "6"] f) ∧
    (∀ f, ¬ PermittedFraming req [field "Content-Length" "+5"] f) ∧
    PermittedFraming req [field "Content-Length" "5, 5"] (.length 5) ∧
    PermittedFraming req [field "Content-Length" "5", field "content-length" "5"] (.length 5) :=
  ⟨rejected_of_invalid_cl _ _ rfl (by decide +kernel) (by decide +kernel),
    rejected_of_invalid_cl _ _ rfl (by decide +kernel) (by decide +kernel),
    rejected_of_invalid_cl _ _ rfl (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel⟩

/-- Items 6-8: a valid `Content-Length` gives the length, 0 included;
without either header a request has no body and a response runs until close. -/
example : PermittedFraming req [field "Content-Length" "42"] (.length 42) ∧
    PermittedFraming req [field "Content-Length" "0"] (.length 0) ∧
    ¬ PermittedFraming req [field "Content-Length" "0"] .noBody ∧
    PermittedFraming req [field "Host" "example.com"] .noBody ∧
    PermittedFraming (resp 200) [] .untilClose := by decide +kernel

/-- RFC 9110 section 5.6.4: a comma inside a quoted parameter does not split the list, so the
final coding is `chunked`. -/
example : chunkedFinal [field "Transfer-Encoding" "foo;p=\"a,chunked\", chunked"] = true ∧
    chunkedFinal [field "Transfer-Encoding" "chunked, foo;p=\"a,chunked\""] = false := by
  decide +kernel

/-- Sections 6.3 items 4 and 8: a close-delimited body forbids a persistent connection, even when
no section 6.1 rule applies. -/
example : ¬ Permitted (resp 200) [] .untilClose true ∧ Permitted (resp 200) [] .untilClose false ∧
    ¬ Permitted (resp 200) [field "Transfer-Encoding" "gzip"] .untilClose true ∧
    Permitted req [field "Content-Length" "5"] (.length 5) true ∧
    ¬ Permitted req [field "Content-Length" "5", field "Transfer-Encoding" "chunked"] .chunked true := by
  decide +kernel

/-- RFC 9110 section 10.1.4: a final member is chunked only when it is a well-formed
`transfer-coding`. A dangling `;` or a parameter without a value is malformed, so the final
coding is not chunked and item 4 rejects the request; a parameter with a token or quoted-string
value is accepted (section 7.1 only says it SHOULD be treated as an error). -/
example : chunkedFinal [field "Transfer-Encoding" "chunked;"] = false ∧
    chunkedFinal [field "Transfer-Encoding" "chunked;foo"] = false ∧
    chunkedFinal [field "Transfer-Encoding" "chunked ; foo = bar"] = true ∧
    chunkedFinal [field "Transfer-Encoding" "chunked;foo=\"a;b\""] = true ∧
    chunkedFinal [field "Transfer-Encoding" "chunked;foo=\"a"] = false ∧
    (∀ f, ¬ PermittedFraming req [field "Transfer-Encoding" "chunked;"] f) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  exact rejected_of_request_te _ _ rfl rfl (by decide +kernel) (by decide +kernel)

/-- RFC 9112 section 6.1: `Transfer-Encoding = #transfer-coding`. A malformed member makes the list
end in no recognized coding even when a later member is `chunked`, on one line or across two, so
item 4 rejects the request and reads the response until close. -/
example : chunkedFinal [field "Transfer-Encoding" "chunked;, chunked"] = false ∧
    chunkedFinal [field "Transfer-Encoding" "chunked;", field "Transfer-Encoding" "chunked"] = false ∧
    chunkedFinal [field "Transfer-Encoding" "gzip, , chunked"] = true ∧
    (∀ f, ¬ PermittedFraming req [field "Transfer-Encoding" "chunked;, chunked"] f) ∧
    PermittedFraming (resp 200) [field "Transfer-Encoding" "chunked;, chunked"] .untilClose := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  exact rejected_of_request_te _ _ rfl rfl (by decide +kernel) (by decide +kernel)

/-- Section 6.1: close after a request with both headers, and after HTTP/1.0 with
`Transfer-Encoding`; neither obligation applies to a request with `Content-Length` alone. -/
example : mustClose req [field "Content-Length" "5", field "Transfer-Encoding" "chunked"] = true ∧
    mustClose { role := .response .other 200, version := (1, 0) }
      [field "Transfer-Encoding" "chunked"] = true ∧
    mustClose req [field "Content-Length" "5"] = false := by decide +kernel

/-- Section 11.2: with both headers the two readers disagree, so `readers_agree` needs its
premise: the `Content-Length`-preferring reader sees no body, the section 6.3 reader a chunked
one. -/
example :
    (clPreferring req [field "Content-Length" "0", field "Transfer-Encoding" "chunked"]).map
        Framing.boundary = some .noBody ∧
    (tePreferring req [field "Content-Length" "0", field "Transfer-Encoding" "chunked"]).map
        Framing.boundary = some .chunked := by decide +kernel

/-- Section 11.2: differing `Content-Length` lines also split the readers (first versus last
line); section 6.3 rejects the message. -/
example : clPreferring req [field "Content-Length" "1", field "Content-Length" "2"] =
      some (.length 1) ∧
    tePreferring req [field "Content-Length" "1", field "Content-Length" "2"] =
      some (.length 2) := by decide +kernel

/-- RFC 9112 section 5.1: a request with whitespace between a field name and its colon is refused
(a trailing SP or HTAB in the extracted name); in a response the line names no framing header.
RFC 9110 section 5.5: CR, LF or NUL in any field value is refused, an HTAB inside a value is
not. -/
example : (∀ f, ¬ PermittedFraming req [field "Content-Length " "5"] f) ∧
    (∀ f, ¬ PermittedFraming req [field "Host\t" "a", field "Content-Length" "5"] f) ∧
    PermittedFraming (resp 200) [field "Content-Length " "5"] .untilClose ∧
    (∀ f, ¬ PermittedFraming (resp 200) [field "Transfer-Encoding" "chunked\x00"] f) ∧
    (∀ f, ¬ PermittedFraming (resp 204) [field "X" "a\rb"] f) ∧
    (∀ f, ¬ PermittedFraming req [field "X" "a\nb", field "Content-Length" "5"] f) ∧
    PermittedFraming req [field "X" "a\tb", field "Content-Length" "5"] (.length 5) :=
  ⟨rejected_of_refused _ _ (by decide +kernel), rejected_of_refused _ _ (by decide +kernel),
    by decide +kernel, rejected_of_refused _ _ (by decide +kernel),
    rejected_of_refused _ _ (by decide +kernel), rejected_of_refused _ _ (by decide +kernel),
    by decide +kernel⟩

/-- RFC 9931 section 8: a proxy closes after rejecting an HTTP/1.1 CONNECT request, a
length-delimited 407 included and whatever the response's own version, unless it knows the client
waits for a 2xx response. A 2xx starts the tunnel and a 1xx rejects nothing; an invalid status
counts as a rejection (RFC 9110 section 15); the section applies only to HTTP/1.1 requests and
only to CONNECT. -/
example : mustClose { role := .response .connect 407 } [field "Content-Length" "0"] = true ∧
    ¬ Permitted { role := .response .connect 407 } [field "Content-Length" "0"] (.length 0) true ∧
    Permitted { role := .response .connect 407 } [field "Content-Length" "0"] (.length 0) false ∧
    ¬ Permitted { role := .response .connect 407, version := (1, 0) } [field "Content-Length" "0"]
      (.length 0) true ∧
    mustClose { role := .response .connect 407, connectClientWaits := true }
      [field "Content-Length" "0"] = false ∧
    mustClose { role := .response .connect 200 } [] = false ∧
    mustClose { role := .response .connect 100 } [] = false ∧
    mustClose { role := .response .connect 600 } [] = true ∧
    mustClose { role := .response .connect 407, requestVersion := (1, 0) } [] = false ∧
    mustClose { role := .response .other 407 } [field "Content-Length" "0"] = false := by
  decide +kernel

/-- Near misses of the input-validation table (COVERAGE.md): a name that only extends
`Content-Length` is another field; `Content-Length` values that are empty or contain a space are
invalid, an empty list element is ignored (RFC 9110 section 5.6.1.2), and surrounding whitespace
that extraction would have removed does not change the length; a coding name with a space is
not `chunked`; an invalid status code frames like a 5xx. -/
example : PermittedFraming req [field "Content-Lengths" "5"] .noBody ∧
    (∀ f, ¬ PermittedFraming req [field "Content-Length" ""] f) ∧
    (∀ f, ¬ PermittedFraming req [field "Content-Length" "5 5"] f) ∧
    PermittedFraming req [field "Content-Length" ", 5"] (.length 5) ∧
    PermittedFraming req [field "Content-Length" " 5 "] (.length 5) ∧
    chunkedFinal [field "Transfer-Encoding" "chunk ed"] = false ∧
    PermittedFraming (resp 600) [field "Content-Length" "5"] (.length 5) :=
  ⟨by decide +kernel, rejected_of_invalid_cl _ _ rfl (by decide +kernel) (by decide +kernel),
    rejected_of_invalid_cl _ _ rfl (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Serialization of a field section (RFC 9112 sections 2.1 and 5) refuses invalid field lines
(RFC 9110 sections 5.1 and 5.5): a value with CR LF would start another field line, a name with a
space or an empty name is not a token, and NUL or leading whitespace is not a `field-value`. -/
example : serializeFields [field "Host" "a", field "Accept" "*/*"] =
      some (octets "Host: a\r\nAccept: */*\r\n\r\n") ∧
    serializeFields [field "X" "ok\r\nContent-Length: 0"] = none ∧
    serializeFields [field "Host" "a", field "Bad Name" "b"] = none ∧
    serializeFields [field "" "a"] = none ∧
    serializeFields [field "X" "a\x00b"] = none ∧
    serializeFields [field "X" " a"] = none := by decide +kernel

end Rfc9112.Examples
