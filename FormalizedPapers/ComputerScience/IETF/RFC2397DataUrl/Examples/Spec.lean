/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC2397DataUrl.DataUrl

/-!
# RFC 2397 examples and boundary cases

The RFC's examples (with verified erratum 2009's corrected escape) and invalid inputs, by
`decide +kernel`.
-/

set_option autoImplicit false

namespace DataUrl.Examples

open DataUrl Rfc9111Cache


example : (parse? cs!"data:,A%20brief%20note").map (·.data) =
    some cs!"A%20brief%20note" := by decide +kernel
example : percentDecode cs!"A%20brief%20note" =
    some (cs!"A brief note".map Char.toNat) := by decide +kernel
-- The §4 example as published is not a data URL ("%fg" is not an escape); verified erratum 2009
-- corrects it to "%be%d3%be".
example : parse? cs!"data:text/plain;charset=iso-8859-7,%be%fg%be" = none := by
  decide +kernel
example : (parse? cs!"data:text/plain;charset=iso-8859-7,%be%d3%be").map (·.data) =
    some cs!"%be%d3%be" := by decide +kernel
example : percentDecode cs!"%be%fg%be" = none := by decide +kernel
example : percentDecode cs!"%be%d3%be" = some [0xbe, 0xd3, 0xbe] := by decide +kernel
-- Characters outside `uric` (a space, "#", "{") make the URL invalid.
example : parse? cs!"data:,a b" = none := by decide +kernel
example : parse? cs!"data:,a#b" = none := by decide +kernel
example : parse? cs!"data:,{}" = none := by decide +kernel
-- Escaped type, subtype and attribute are checked after decoding: "%2F" is a "/" inside the
-- type, "%00" a control in an attribute.
example : parse? cs!"data:text%2Fplain/x," = none := by decide +kernel
example : parse? cs!"data:a/b;%00=x," = none := by decide +kernel
-- An escaped value may carry any US-ASCII octet, as a quoted string could (here a whole quoted
-- string with an HTAB, and a NUL); octets above 0x7F are not US-ASCII.
example : (parse? cs!"data:text/plain;foo=%22a%09b%22,x").isSome = true := by decide +kernel
example : (parse? cs!"data:a/b;c=%00,").isSome = true := by decide +kernel
example : parse? cs!"data:a/b;c=%80," = none := by decide +kernel
example : (parse? cs!"data:a/b;c=%2F,x").isSome = true := by decide +kernel
-- A literal tspecial in a value is neither a token nor escaped: `/` is rejected, `%2F` accepted.
example : parse? cs!"data:a/b;c=/,x" = none := by decide +kernel
example : parse? cs!"data:a/b;c=a?b,x" = none := by decide +kernel
example : (parse? cs!"data:a/b;c=d%20e,x").isSome = true := by decide +kernel
example : (parse? cs!"data:te%78t/plain,x").map (·.mediaType) =
    some (some (cs!"te%78t", cs!"plain")) := by decide +kernel
example : parse? cs!"data:application/vnd-xxx-query,select_vcount,fcol_from_fieldtable/local" =
    some ⟨some (cs!"application", cs!"vnd-xxx-query"), [], false,
      cs!"select_vcount,fcol_from_fieldtable/local"⟩ := by decide +kernel
/-- The §4 GIF example in full, with the presentation line breaks removed. -/
def gifUrl : List Char :=
  cs!"data:image/gif;base64," ++
    cs!"R0lGODdhMAAwAPAAAAAAAP///ywAAAAAMAAwAAAC8IyPqcvt3wCcDkiLc7C0qwyGHhSWpjQu5yqmCYsapyuvUUlvON" ++
    cs!"mOZtfzgFzByTB10QgxOR0TqBQejhRNzOfkVJ+5YiUqrXF5Y5lKh/DeuNcP5yLWGsEbtLiOSpa/TPg7JpJHxyendzWT" ++
    cs!"BfX0cxOnKPjgBzi4diinWGdkF8kjdfnycQZXZeYGejmJlZeGl9i2icVqaNVailT6F5iJ90m6mvuTS4OK05M0vDk0Q4" ++
    cs!"XUtwvKOzrcd3iq9uisF81M1OIcR7lEewwcLp7tuNNkM3uNna3F2JQFo97Vriy/Xl4/f1cf5VWzXyym7PHhhx4dbgYK" ++
    cs!"AAA7"

example : (parse? gifUrl).map (fun p => (p.mediaType, p.base64, p.data.length)) =
    some (some (cs!"image", cs!"gif"), true, 364) := by decide +kernel
-- "text/plain" omitted but a charset supplied; a parameter before ";base64".
example : (parse? cs!"data:;charset=UTF-8,Hello").isSome = true := by decide +kernel
example : (parse? cs!"data:text/plain;charset=utf-8;base64,SGVsbG8=").map
    (fun p => (p.params.length, p.base64)) = some (1, true) := by decide +kernel
-- The ";base64" marker is matched in any letter case (RFC 2045 §6.1).
example : (parse? cs!"data:text/plain;BASE64,SGVsbG8=").map (·.base64) = some true ∧
    (parse? cs!"data:text/plain;Base64,SGVsbG8=").map (·.base64) = some true := by decide +kernel
-- Media types are checked as tokens only; registration is not checked.
example : (parse? cs!"data:foo/bar,x").isSome = true := by decide +kernel
-- ";base64" must come last; a trailing ";" leaves an empty parameter, which is invalid.
example : parse? cs!"data:text/plain;base64;charset=utf-8,SGVsbG8=" = none := by
  decide +kernel
example : parse? cs!"data:text/plain;charset=utf-8;,hello" = none := by decide +kernel
example : percentDecode cs!"1+1=2" = some [49, 43, 49, 61, 50] := by decide +kernel
-- A character outside US-ASCII is not a URL character and does not decode.
example : percentDecode ['a', Char.ofNat 0x20AC] = none := by decide +kernel
-- Following the reading of erratum 5923, values are tokens with %xx escapes, and an escaped
-- DQUOTE is content, not quoting: the first literal "," still ends the metadata.
example : (parse? cs!"data:text/plain;foo=%22a,b%22,x").map (fun p => (p.params, p.data)) =
    some ([(cs!"foo", cs!"%22a")], cs!"b%22,x") := by decide +kernel

end DataUrl.Examples
