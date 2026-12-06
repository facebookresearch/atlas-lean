/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Policy

/-! Grammar, recovery, grouping and decision boundaries. All tests use kernel reduction. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

private def utf8Cases : List (List UInt8 × Bool) :=
  [([], true), ([0x21], true), ([0x22], true), ([0x23], false), ([0x24], true),
   ([0x7f], true), ([0x00], false), ([0x20], false), ([0x80], false),
   ([0xc2, 0x80], true), ([0xdf, 0xbf], true), ([0xc0, 0xaf], false),
   ([0xc2], false), ([0xe0, 0xa0, 0x80], true), ([0xe0, 0x9f, 0x80], false),
   ([0xed, 0x9f, 0xbf], true), ([0xed, 0xa0, 0x80], false),
   ([0xf0, 0x90, 0x80, 0x80], true), ([0xf0, 0x8f, 0xbf, 0xbf], false),
   ([0xf4, 0x8f, 0xbf, 0xbf], true), ([0xf4, 0x90, 0x80, 0x80], false),
   ([0xf5, 0x80, 0x80, 0x80], false), ([0xff], false), ([0xe3, 0x83], false)]

/-- Twenty-four UTF-8/ASCII boundaries, including overlong encodings and surrogates. -/
theorem utf8_boundary_table :
    utf8Cases.all (fun (bs, expected) => decide (validPathChars bs = expected)) = true := by
  decide +kernel

/-- Only SP and HTAB are grammar whitespace; VT, FF and NBSP are not. -/
theorem whitespace_alphabet :
    ([9, 11, 12, 32, 160] : List UInt8).map isWS = [true, false, false, true, false] := by
  decide +kernel

/-- Crawler tokens are nonempty identifiers; wildcard is a record value, not a crawler token. -/
theorem product_token_alphabet :
    ["", "*", "Bot2", "Bot/one", "Bot-One_Two", "ツ"].map
      (fun s => validIdentifier (octets s)) = [false, false, false, false, true, false] := by
  decide +kernel

/-- Invalid caller tokens are reported, not evaluated as an unmatched agent. -/
theorem invalid_caller_token : evaluate publishedSyntax recommendedMatching "Bot2" "" "/" = none := by
  decide +kernel

/-- All three ABNF newline forms are recognized, including mixed endings. -/
theorem mixed_newlines :
    physicalLines (octets "a\r\nb\rc\n") =
      [⟨octets "a", true⟩, ⟨octets "b", true⟩, ⟨octets "c", true⟩] := by
  decide +kernel

/-- Whitespace surrounding the keyword, colon and value is permitted. -/
theorem legal_whitespace :
    parseLine publishedSyntax (octets " \tDiSaLlOw\t: \t/a\t ") =
      .rule ⟨false, octets "/a"⟩ := by
  decide +kernel

/-- Embedded unencoded whitespace is not part of a path-pattern. -/
theorem embedded_space_rejected :
    parseLine publishedSyntax (octets "Disallow: /a b") = .malformed := by
  decide +kernel

/-- Missing-colon leniency is not silently inherited from an implementation. -/
theorem missing_colon_rejected :
    parseLine publishedSyntax (octets "Disallow /a") = .malformed := by
  decide +kernel

/-- Similar-looking extension keys do not become defined records. -/
theorem key_prefix_not_directive :
    parseLine publishedSyntax (octets "Disallowed: /a") = .other := by
  decide +kernel

/-- A comment marker terminates a value, even without preceding whitespace. -/
theorem inline_comment :
    parseLine publishedSyntax (octets "Disallow: /a#b") = .rule ⟨false, octets "/a"⟩ := by
  decide +kernel

/-- §2.2 defines `comment = "#" *(UTF8-char-noctl / WS / "#")`, so a comment may contain a
further `#` and the rule before it stays in force. -/
theorem comment_may_contain_hash :
    parseLine publishedSyntax (octets "Allow: /private #x#y") = .rule ⟨true, octets "/private"⟩ := by
  decide +kernel

/-- A Sitemap between agent lines cannot prevent maximal grouping. -/
theorem sitemap_does_not_split_agents :
    evaluate publishedSyntax recommendedMatching "a"
      "User-agent: a\nSitemap: https://example.com/map.xml\nUser-agent: b\nDisallow: /\n"
      "/x" = some false := by
  decide +kernel

/-- Blank lines between agent lines also preserve one group. -/
theorem blank_does_not_split_agents :
    evaluate publishedSyntax recommendedMatching "a"
      "User-agent: a\n\nUser-agent: b\nDisallow: /\n" "/x" = some false := by
  decide +kernel

/-- Empty rules count for syntax boundaries even when ignored by the decision procedure. -/
theorem empty_rule_ends_agent_prefix :
    parse publishedSyntax "User-agent: a\nDisallow:\nUser-agent: b\nDisallow: /\n" =
      [⟨[octets "a"], [⟨false, []⟩]⟩, ⟨[octets "b"], [⟨false, octets "/"⟩]⟩] := by
  decide +kernel

/-- An invalid agent line is skipped rather than terminating the existing group. -/
theorem malformed_agent_recovery :
    evaluate publishedSyntax recommendedMatching "a"
      "User-agent: a\nDisallow: /x\nUser-agent: invalid/one\nDisallow: /y\n"
      "/y" = some false := by
  decide +kernel

/-- A malformed UTF-8 rule does not discard the next valid rule. -/
theorem malformed_utf8_recovery :
    allows recommendedMatching (octets "a")
      (parseBytes publishedSyntax
        (octets "User-agent: a\nDisallow: /" ++ [0xff] ++ octets "\nDisallow: /private\n"))
      (octets "/private") = false := by
  decide +kernel

/-- Orphan rules are ignored rather than becoming a wildcard group. -/
theorem orphan_rule_ignored :
    evaluate publishedSyntax recommendedMatching "a" "Disallow: /\n" "/x" = some true := by
  decide +kernel

/-- The default empty-pattern policy follows Google's robotstxt library. -/
theorem empty_disallow_ignored :
    evaluate publishedSyntax recommendedMatching "a" "User-agent: a\nDisallow:\n" "/x" = some true := by
  decide +kernel

/-- The separate empty-prefix reading is observable. -/
theorem empty_disallow_literal :
    evaluate publishedSyntax literalMatching "a" "User-agent: a\nDisallow:\n" "/x" = some false := by
  decide +kernel

/-- Every wildcard group contributes rules when no explicit group matches. -/
theorem multiple_wildcard_groups :
    evaluate publishedSyntax recommendedMatching "a"
      "User-agent: *\nDisallow: /x\nUser-agent: *\nDisallow: /y\n" "/y" = some false := by
  decide +kernel

/-- Product-token matching is exact, not substring or prefix matching. -/
theorem agent_match_is_exact :
    evaluate publishedSyntax recommendedMatching "Example"
      "User-agent: ExampleBot\nDisallow: /\n" "/x" = some true := by
  decide +kernel

/-- Published syntax does not accept an unterminated final rule. -/
theorem strict_final_line :
    evaluate publishedSyntax recommendedMatching "a" "User-agent: a\nDisallow: /x" "/x" = some true := by
  decide +kernel

/-- The explicitly lenient syntax processes the final rule. -/
theorem lenient_final_line :
    evaluate lenientSyntax recommendedMatching "a" "User-agent: a\nDisallow: /x" "/x" = some false := by
  decide +kernel

/-- A full BOM is removed only under the explicitly lenient profile. -/
theorem lenient_initial_bom :
    parseBytes lenientSyntax ([0xef, 0xbb, 0xbf] ++ octets "User-agent: a\nDisallow: /\n") =
      [⟨[octets "a"], [⟨false, octets "/"⟩]⟩] := by
  decide +kernel

/-- Published grammar leaves a BOM-prefixed agent line malformed. -/
theorem strict_initial_bom :
    parseBytes publishedSyntax ([0xef, 0xbb, 0xbf] ++ octets "User-agent: a\nDisallow: /\n") = [] := by
  decide +kernel

/-- Equal-specificity but different patterns use the explicitly chosen allow-on-tie policy. -/
theorem allow_wins_distinct_tie :
    rulesAllow recommendedMatching [⟨false, octets "/a*"⟩, ⟨true, octets "/ab"⟩]
      (octets "/ab") = true := by
  decide +kernel

/-- An end-anchor contributes one specificity octet, as in Google's robotstxt library. -/
theorem anchor_counts_for_specificity :
    rulesAllow recommendedMatching [⟨false, octets "/a$"⟩, ⟨true, octets "/a"⟩]
      (octets "/a") = false := by
  decide +kernel

/-- REP rule matching always leaves the robots.txt file itself accessible. -/
theorem robots_implicit_allow :
    evaluate publishedSyntax recommendedMatching "a" "User-agent: *\nDisallow: /\n"
      "/robots.txt" = some true := by
  decide +kernel

/-- The implicit exception is not silently broadened to a different URI with a query. -/
theorem robots_query_not_implicitly_allowed :
    evaluate publishedSyntax recommendedMatching "a" "User-agent: *\nDisallow: /\n"
      "/robots.txt?x" = some false := by
  decide +kernel

/-- Thirty wildcards do not make matching exponential: the automaton keeps at most one state per
pattern suffix, while a backtracking search over wildcard splits needs about 2^32 calls here. -/
theorem many_wildcards_no_match :
    matchPattern (.literal 0x2f :: ((List.replicate 30 [Atom.star, .literal 0x61]).flatten ++
      [.literal 0x62])) (0x2f :: List.replicate 30 0x61) = false := by
  decide +kernel

/-- The same pattern matches once the input supplies the final `b`. -/
theorem many_wildcards_match :
    matchPattern (.literal 0x2f :: ((List.replicate 30 [Atom.star, .literal 0x61]).flatten ++
      [.literal 0x62])) (0x2f :: List.replicate 30 0x61 ++ [0x62]) = true := by
  decide +kernel

end RobotsTest
