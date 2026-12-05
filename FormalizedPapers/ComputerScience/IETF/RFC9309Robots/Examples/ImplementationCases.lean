/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Access

/-! Boundary cases on which implementations can diverge from the RFC. They pin the model's reading;
they are not implementation oracles. IMPLEMENTATION.md explains each. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

/-- A wildcard restriction applies to every crawler without a group of its own. -/
theorem wildcard_applies_without_own_group :
    evaluate publishedSyntax recommendedMatching "OtherBot"
      "User-agent: *\nDisallow: /\n" "/page" = some false := by
  decide +kernel

/-- An explicit restrictive group overrides a permissive wildcard group. -/
theorem explicit_deny_overrides_wildcard_allow :
    evaluate publishedSyntax recommendedMatching "ExampleBot"
      "User-agent: *\nAllow: /\nUser-agent: ExampleBot\nDisallow: /\n" "/page" = some false := by
  decide +kernel

/-- The published grammar rejects the whole NUL-bearing rule. -/
theorem nul_rule_rejected :
    parseLine publishedSyntax (octets "Disallow: /private" ++ [0] ++ octets "x") =
      .malformed := by
  decide +kernel

/-- Strict rejection differs from truncating the rule to /private. -/
theorem nul_rule_not_applied :
    allows recommendedMatching (octets "ExampleBot")
      (parseBytes publishedSyntax
        (octets "User-agent: *\nDisallow: /private" ++ [0] ++ octets "x\n"))
      (octets "/private") = true := by
  decide +kernel

/-- The same input after Google's NUL-to-end-of-line truncation would deny. No such mode is implicit. -/
theorem nul_truncated_counterpart_denies :
    evaluate publishedSyntax recommendedMatching "ExampleBot"
      "User-agent: *\nDisallow: /private\n" "/private" = some false := by
  decide +kernel

/-- With correctly parsed URI components, userinfo cannot leak into the matched path. -/
theorem semicolon_userinfo_not_in_path :
    let origin : Fetch.Origin := ⟨"https", some ⟨"example.com", none, some "u;p"⟩⟩
    evaluateDecision recommendedMatching "ExampleBot"
      ⟨origin, .rules (parse publishedSyntax "User-agent: ExampleBot\nDisallow: /private\n")⟩
      ⟨origin, "/private", none⟩ = some false := by
  decide +kernel

/-- A permissive file for the default port cannot decide a request to port 8443. -/
theorem different_port_cannot_borrow_rules :
    let normal : Fetch.Origin := ⟨"https", some ⟨"example.com", some "443", none⟩⟩
    let alternate : Fetch.Origin := ⟨"https", some ⟨"example.com", some "8443", none⟩⟩
    evaluateDecision recommendedMatching "ExampleBot" ⟨normal, .allowAll⟩
      ⟨alternate, "/private", none⟩ = none := by
  decide +kernel

/-- Wildcards run over comparison octets, including the hex digits of a literal escape. -/
theorem wildcard_can_end_inside_escape :
    ruleMatches recommendedMatching ⟨false, octets "/p/x*A$"⟩ (octets "/p/x*") = true := by
  decide +kernel

end RobotsTest
