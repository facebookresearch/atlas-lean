/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6749OAuthRedirect.Spec

/-!
# Examples: RFC 6749, RFC 9700 and RFC 8252

The URIs of RFC 8252 §7.1 and §7.3 (`com.example.app:/oauth2redirect/example-provider`,
`http://127.0.0.1:51004/oauth2redirect/example-provider`,
`http://[::1]:61023/oauth2redirect/example-provider`) and their boundaries.
-/

namespace Rfc6749Test.Redirect

open Rfc3986Uri Rfc6749.Redirect

/-! ## RFC 6749 §3.1.2: absolute URI, no fragment -/

example : validAbsoluteUri (ascii "https://client.example.com/cb") = true := by decide +kernel
example : validAbsoluteUri (ascii "https://client.example.com/cb?x=1") = true := by decide +kernel
example : validAbsoluteUri (ascii "com.example.app:/oauth2redirect/example-provider") = true := by
  decide +kernel
/-- A fragment, even an empty one, is refused. -/
example : validAbsoluteUri (ascii "https://client.example.com/cb#frag") = false ∧
    validAbsoluteUri (ascii "https://client.example.com/cb#") = false := by decide +kernel
/-- Relative references and strings outside the RFC 3986 grammar are refused. -/
example : validAbsoluteUri (ascii "client.example.com/cb") = false ∧ validAbsoluteUri (ascii "/cb") = false ∧
    validAbsoluteUri (ascii "https://client.example.com/c b") = false ∧
    validAbsoluteUri (ascii "https://client.example.com:80x/cb") = false := by decide +kernel

/-! ## RFC 9700 §4.1.3: exact string matching -/

/-- The registered URI itself matches; case changes, a trailing slash, an added query, a longer
path and a scheme change do not. -/
example :
    let reg := [ascii "https://client.example.com/cb"]
    redirectMatches false reg (ascii "https://client.example.com/cb") = true ∧
    redirectMatches false reg (ascii "https://CLIENT.example.com/cb") = false ∧
    redirectMatches false reg (ascii "https://client.example.com/cb/") = false ∧
    redirectMatches false reg (ascii "https://client.example.com/cb?state=x") = false ∧
    redirectMatches false reg (ascii "https://client.example.com/cb/evil") = false ∧
    redirectMatches false reg (ascii "http://client.example.com/cb") = false := by decide +kernel

/-- Any registered URI may match. -/
example : redirectMatches false [ascii "https://a.example/x", ascii "https://client.example.com/cb"]
    (ascii "https://client.example.com/cb") = true := by decide +kernel

/-! ## RFC 8252 §7.3: the loopback port -/

/-- The RFC 8252 §7.3 examples, registered without a port and requested with one. -/
example :
    redirectMatches true [ascii "http://127.0.0.1/oauth2redirect/example-provider"]
      (ascii "http://127.0.0.1:51004/oauth2redirect/example-provider") = true ∧
    redirectMatches true [ascii "http://[::1]/oauth2redirect/example-provider"]
      (ascii "http://[::1]:61023/oauth2redirect/example-provider") = true := by decide +kernel

/-- Ports may differ in both directions, and the scheme matches case-insensitively when both
sides spell it the same. -/
example :
    redirectMatches true [ascii "http://127.0.0.1:8080/cb"] (ascii "http://127.0.0.1:9090/cb") = true ∧
    redirectMatches true [ascii "http://127.0.0.1:8080/cb"] (ascii "http://127.0.0.1/cb") = true ∧
    redirectMatches true [ascii "HTTP://127.0.0.1:8000/cb"] (ascii "HTTP://127.0.0.1:9000/cb") = true := by
  decide +kernel

/-- Boundaries: the rest must match as written; `localhost`, `https`, a longer host, userinfo,
the other loopback literal and a web client get no exception. -/
example :
    redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://127.0.0.1:51004/other") = false ∧
    redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://127.0.0.1:51004/cb?x=1") = false ∧
    redirectMatches true [ascii "http://localhost/cb"] (ascii "http://localhost:51004/cb") = false ∧
    redirectMatches true [ascii "https://127.0.0.1/cb"] (ascii "https://127.0.0.1:51004/cb") = false ∧
    redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://127.0.0.1.evil/cb") = false ∧
    redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://u@127.0.0.1:1/cb") = false ∧
    redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://[::1]:1/cb") = false ∧
    redirectMatches true [ascii "Http://127.0.0.1:8000/cb"] (ascii "http://127.0.0.1:9000/cb") = false ∧
    redirectMatches false [ascii "http://127.0.0.1/cb"] (ascii "http://127.0.0.1:51004/cb") = false := by
  decide +kernel

/-- A port that is not digits makes the URI invalid, so no exception applies. -/
example : redirectMatches true [ascii "http://127.0.0.1/cb"] (ascii "http://127.0.0.1:8a/cb") = false := by
  decide +kernel

/-! ## RFC 6749 §4.1.3: the token request -/

example :
    tokenRedirectOK (some (ascii "https://client.example.com/cb"))
      (some (ascii "https://client.example.com/cb")) = true ∧
    tokenRedirectOK (some (ascii "https://client.example.com/cb")) none = false ∧
    tokenRedirectOK (some (ascii "https://client.example.com/cb"))
      (some (ascii "https://client.example.com/cb/")) = false ∧
    tokenRedirectOK none none = true ∧
    tokenRedirectOK none (some (ascii "https://client.example.com/cb")) = true := by decide +kernel

end Rfc6749Test.Redirect
