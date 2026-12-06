/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- the parser assertions of `folly/test/UriTest.cpp` mirrored as vectors
  from folly (https://github.com/meta/folly), commit `e835c86aa0b44b3082e53464c5a55c119f7eabce`, distributed under the Apache License, Version 2.0 by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Relation.Folly

/-!
# Vectors for folly's `Uri` parser and percent-decoding

The parser vectors mirror assertions of folly's `folly/test/UriTest.cpp`; the decoding
vectors use RFC 3986 §2.1 triplets.
-/

namespace Rfc3986UriTest.Folly
open Rfc3986Uri Rfc3986Uri.Folly
open scoped Rfc3986Uri

/-- folly's parse of a string literal; `none` on an error. -/
def p (s : String) : Option Uri := (tryFromString (ascii s)).toOption

example : p "http://www.facebook.com/hello/world?query#fragment" =
    some { scheme := ascii "http", username := [], password := [], host := ascii "www.facebook.com",
           hasAuthority := true, port := 0, path := ascii "/hello/world", query := ascii "query",
           fragment := ascii "fragment" } := by decide +kernel
example : (p "http://www.facebook.com:8080/hello/world?query#fragment").map Uri.port = some 8080 := by
  decide +kernel
example : (p "http://127.0.0.1:8080/hello/world?query#fragment").map Uri.host = some (ascii "127.0.0.1") := by
  decide +kernel
example : (p "http://[::1]:8080/hello/world?query#fragment").map (fun u => (u.host, u.hostname)) =
    some (ascii "[::1]", ascii "::1") := by decide +kernel
example : (p "http://[2401:db00:20:7004:face:0:29:0]:8080/hello/world?query").map
    (fun u => (u.hostname, u.fragment)) = some (ascii "2401:db00:20:7004:face:0:29:0", []) := by
  decide +kernel
example : (p "http://user:pass@host.com/").map (fun u => (u.username, u.password, u.host)) =
    some (ascii "user", ascii "pass", ascii "host.com") := by decide +kernel
example : (p "foo:bar").map (fun u => (u.scheme, u.hasAuthority, u.path)) =
    some (ascii "foo", false, ascii "bar") := by decide +kernel
example : (p "HTTP://h/").map Uri.scheme = some (ascii "http") := by decide +kernel
example : p "2http://www.facebook.com/" = none ∧ p "http://www.facebook.com:8080abc/" = none := by
  decide +kernel
-- a bracket inside a reg-name fails in the authority, not before it
example : (match tryFromString (ascii "http://www[facebook]com") with
    | .error .invalidAuthority => true | _ => false) = true := by decide +kernel

/-! Percent-decoding of RFC 3986 §2.1 triplets (`%20` is the space octet); folly also reads
`+` as a space in QUERY mode. -/

example : tryUriUnescape .all (ascii "%20") = some (ascii " ") := by decide +kernel
example : tryUriUnescape .all (ascii "a%2Fb") = some (ascii "a/b") := by decide +kernel
example : tryUriUnescape .query (ascii "a+b") = some (ascii "a b") ∧
    tryUriUnescape .all (ascii "a+b") = some (ascii "a+b") := by decide +kernel
/-- A `%` needs two hex digits. -/
example : tryUriUnescape .all (ascii "a%2") = none ∧ tryUriUnescape .all (ascii "a%2G") = none := by
  decide +kernel
/-- Unreserved characters (§2.3) pass through escaping unchanged. -/
example : uriEscape .all (ascii "a~b-c_d.e") = ascii "a~b-c_d.e" := by decide +kernel

end Rfc3986UriTest.Folly
