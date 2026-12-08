/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Policy

/-! Encoding examples from RFC 9309 Figures 4 and 6, plus boundary counterexamples. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

/-- Figure 4, row 1: URI syntax delimiters are already serialized. -/
theorem query_delimiters_preserved :
    normalizeUri .canonical (octets "/foo/bar?baz=quz") = octets "/foo/bar?baz=quz" := by
  decide +kernel

/-- Figure 4, row 2: a URI occurring as query data is encoded before inserting delimiters. -/
theorem query_value_encoded :
    octets "/foo/bar?baz=" ++ encodeData (octets "https://foo.bar") =
      octets "/foo/bar?baz=https%3A%2F%2Ffoo.bar" := by
  decide +kernel

/-- Figure 4's explicitly supplied E3 83 84 bytes encode U+30C4, not U+E38384. -/
theorem katakana_utf8_octets : octets "ツ" = [0xe3, 0x83, 0x84] := by
  decide +kernel

/-- The printed U+E38384 label is outside the Unicode scalar range. -/
theorem printed_codepoint_out_of_range : (0x10ffff : Nat) < 0xe38384 := by
  decide

/-- Raw UTF-8 is percent-encoded byte by byte, not by Unicode scalar value. -/
theorem raw_utf8_normalized :
    normalizeUri .canonical (octets "/foo/bar/ツ") = octets "/foo/bar/%E3%83%84" := by
  decide +kernel

/-- Figure 4's raw and escaped UTF-8 spellings have the same comparison form. -/
theorem raw_and_escaped_utf8_match :
    ruleMatches recommendedMatching ⟨false, octets "/foo/bar/ツ"⟩
      (octets "/foo/bar/%E3%83%84") = true := by
  decide +kernel

/-- Figure 4's unreserved URI escapes are decoded. -/
theorem unreserved_uri_decoded :
    normalizeUri .uriOnly (octets "/foo/bar/%62%61%7A") = octets "/foo/bar/baz" := by
  decide +kernel

/-- Canonical mode deliberately normalizes unreserved escapes in rules too. -/
theorem canonical_rule_unreserved :
    ruleMatches recommendedMatching ⟨false, octets "/foo/bar/%62%61%7A"⟩
      (octets "/foo/bar/baz") = true := by
  decide +kernel

/-- URI-only mode does not silently add a rule-side decoding requirement. -/
theorem uri_only_rule_escape_is_preserved :
    ruleMatches literalMatching ⟨false, octets "/foo/bar/%62%61%7A"⟩
      (octets "/foo/bar/baz") = false := by
  decide +kernel

/-- Reserved escaped slash is data and must not become a path separator. -/
theorem escaped_slash_is_not_separator :
    ruleMatches recommendedMatching ⟨false, octets "/a/b"⟩ (octets "/a%2Fb") = false := by
  decide +kernel

/-- Canonical mode compares equivalent hex spellings identically. -/
theorem hex_case_normalization :
    ruleMatches recommendedMatching ⟨false, octets "/%e3%83%84"⟩
      (octets "/%E3%83%84") = true := by
  decide +kernel

/-- The comparison is octet based, so a rule can end part-way through an encoded UTF-8 scalar. -/
theorem partial_utf8_octet_prefix :
    ruleMatches recommendedMatching ⟨false, octets "/%E3"⟩ (octets "/ツ") = true := by
  decide +kernel

/-- Figure 6: an escaped asterisk in the rule denotes a literal, not a wildcard. -/
theorem literal_asterisk_matches :
    ruleMatches recommendedMatching ⟨false, octets "/path/file-with-a-%2A.html"⟩
      (octets "/path/file-with-a-*.html") = true := by
  decide +kernel

/-- The literal-asterisk rule cannot match an arbitrary string in its place. -/
theorem literal_asterisk_not_wildcard :
    ruleMatches recommendedMatching ⟨false, octets "/path/file-with-a-%2A.html"⟩
      (octets "/path/file-with-a-many.html") = false := by
  decide +kernel

/-- Figure 6: escaped dollar in a rule denotes data, not an end anchor. -/
theorem literal_dollar_matches :
    ruleMatches recommendedMatching ⟨false, octets "/path/foo-%24"⟩
      (octets "/path/foo-$") = true := by
  decide +kernel

/-- A literal dollar does not prohibit a suffix after the dollar. -/
theorem literal_dollar_allows_suffix :
    ruleMatches recommendedMatching ⟨false, octets "/path/foo-%24"⟩
      (octets "/path/foo-$bar") = true := by
  decide +kernel

/-- Nonterminal raw dollar is literal data under the selected matching profile. -/
theorem interior_dollar_is_literal :
    ruleMatches recommendedMatching ⟨false, octets "/a$b"⟩ (octets "/a$b") = true := by
  decide +kernel

/-- Terminal raw dollar is an anchor and cannot match a longer path. -/
theorem terminal_dollar_anchors :
    ruleMatches recommendedMatching ⟨false, octets "/a$"⟩ (octets "/ab") = false := by
  decide +kernel

/-- A wildcard can consume zero octets. -/
theorem wildcard_empty :
    ruleMatches recommendedMatching ⟨false, octets "/a*b"⟩ (octets "/ab") = true := by
  decide +kernel

/-- A wildcard can cross path and query delimiters. -/
theorem wildcard_crosses_delimiters :
    ruleMatches recommendedMatching ⟨false, octets "/a*b$"⟩ (octets "/a/x?y=b") = true := by
  decide +kernel

/-- Consecutive wildcards remain supported. -/
theorem consecutive_wildcards :
    ruleMatches recommendedMatching ⟨false, octets "/a**b$"⟩ (octets "/ab") = true := by
  decide +kernel

/-- Malformed percent is treated as literal data by this explicitly chosen profile. -/
theorem malformed_percent_literal :
    normalizeUri .canonical (octets "/%zz") = octets "/%25zz" := by
  decide +kernel

/-- The SHOULD case-sensitive policy is the default. -/
theorem default_path_case_sensitive :
    ruleMatches recommendedMatching ⟨false, octets "/A"⟩ (octets "/a") = false := by
  decide +kernel

/-- The explicitly selected case-insensitive alternative is operational, not an inert flag. -/
theorem optional_path_case_insensitive :
    ruleMatches { recommendedMatching with caseSensitive := false }
      ⟨false, octets "/A"⟩ (octets "/a") = true := by
  decide +kernel

end RobotsTest
