/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Policy

/-! Kernel-checked examples from RFC 9309, including explicit witnesses of source conflicts. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

private def simpleExample : String :=
  "User-Agent: *\nDisallow: *.gif$\nDisallow: /example/\nAllow: /publications/\n" ++
  "User-Agent: foobot\nDisallow:/\nAllow:/example/page.html\nAllow:/example/allowed.gif\n" ++
  "User-Agent: barbot\nUser-Agent: bazbot\nDisallow: /example/page.html\nUser-Agent: quxbot\n"

/-- Section 5.1's wildcard rule is accepted under the separately named example syntax. -/
theorem simple_wildcard_gif :
    evaluate exampleSyntax recommendedMatching "OtherBot" simpleExample "/image.gif" = some false := by
  decide +kernel

/-- The same wildcard-leading rule is outside the published ABNF. -/
theorem published_grammar_rejects_wildcard_leading_rule :
    parseLine publishedSyntax (octets "Disallow: *.gif$") = .malformed := by
  decide +kernel

/-- The syntax conflict has an observable effect, not merely a different parse tree. -/
theorem simple_published_grammar_gif :
    evaluate publishedSyntax recommendedMatching "OtherBot" simpleExample "/image.gif" = some true := by
  decide +kernel

/-- The longer publications allow overrides the shorter GIF rule. -/
theorem simple_publications :
    evaluate exampleSyntax recommendedMatching "OtherBot" simpleExample "/publications/a.gif" = some true := by
  decide +kernel

/-- A specific agent's allow overrides its root disallow. -/
theorem simple_foobot_allowed :
    evaluate exampleSyntax recommendedMatching "FOOBOT" simpleExample "/example/allowed.gif" = some true := by
  decide +kernel

/-- A specific agent does not inherit the wildcard group's publication allow. -/
theorem simple_foobot_denied :
    evaluate exampleSyntax recommendedMatching "foobot" simpleExample "/publications/a" = some false := by
  decide +kernel

/-- Consecutive user-agent lines share a group. -/
theorem simple_barbot_denied :
    evaluate exampleSyntax recommendedMatching "barbot" simpleExample "/example/page.html" = some false := by
  decide +kernel

/-- Both names in the shared group receive the same restriction. -/
theorem simple_bazbot_denied :
    evaluate exampleSyntax recommendedMatching "bazbot" simpleExample "/example/page.html" = some false := by
  decide +kernel

/-- The shared group has no wildcard-group GIF restriction. -/
theorem simple_bazbot_gif :
    evaluate exampleSyntax recommendedMatching "bazbot" simpleExample "/image.gif" = some true := by
  decide +kernel

/-- The final empty group is an explicit match and suppresses wildcard fallback. -/
theorem simple_quxbot_empty :
    evaluate exampleSyntax recommendedMatching "quxbot" simpleExample "/example/a.gif" = some true := by
  decide +kernel

private def longestExample : String :=
  "User-Agent: foobot\nAllow: /example/page/\nDisallow: /example/page/disallowed.gif\n"

/-- Counterexample to section 5.2 as printed: `disallow.gif` does not match `disallowed.gif`. -/
theorem printed_longest_example_counterexample :
    evaluate publishedSyntax recommendedMatching "foobot" longestExample
      "/example/page/disallow.gif" = some true := by
  decide +kernel

/-- The separately labeled correction proposed by reported erratum 7124. -/
theorem corrected_longest_example :
    evaluate publishedSyntax recommendedMatching "foobot" longestExample
      "/example/page/disallowed.gif" = some false := by
  decide +kernel

/-- Figure 2 requires merging all matching groups before evaluating rules. -/
theorem repeated_groups_merge :
    rulesFor (octets "ExampleBot")
      (parse publishedSyntax
        "user-agent: ExampleBot\ndisallow: /foo\ndisallow: /bar\nuser-agent: ExampleBot\ndisallow: /baz\n") =
      [⟨false, octets "/foo"⟩, ⟨false, octets "/bar"⟩, ⟨false, octets "/baz"⟩] := by
  decide +kernel

/-- Figure 3: the unrelated specific group does not prevent wildcard fallback. -/
theorem wildcard_fallback :
    evaluate publishedSyntax recommendedMatching "ExampleBot"
      "user-agent: *\ndisallow: /foo\ndisallow: /bar\nuser-agent: BazBot\ndisallow: /baz\n"
      "/foo" = some false := by
  decide +kernel

end RobotsTest
