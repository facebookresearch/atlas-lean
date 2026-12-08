/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Resolve
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Iri

/-!
# RFC examples for syntax, percent-encoding, the IRI mapping and case folding
-/

namespace Rfc3986UriTest.Spec
open Rfc3986Uri
open scoped Rfc3986Uri

/-- The Appendix B components of a string literal. -/
def c (s : String) : Components := split (ascii s)

-- RFC 3986 §3: the component example
example : c "foo://example.com:8042/over/there?name=ferret#nose" =
    ⟨some (ascii "foo"), some (ascii "example.com:8042"), ascii "/over/there",
      some (ascii "name=ferret"), some (ascii "nose")⟩ := by decide +kernel
example : c "urn:example:animal:ferret:nose" =
    ⟨some (ascii "urn"), none, ascii "example:animal:ferret:nose", none, none⟩ := by decide +kernel

-- RFC 3986 §1.1.2 examples split and recompose to themselves
example : ∀ s ∈ [ascii "ftp://ftp.is.co.za/rfc/rfc1808.txt", ascii "http://www.ietf.org/rfc/rfc2396.txt",
    ascii "ldap://[2001:db8::7]/c=GB?objectClass?one", ascii "mailto:John.Doe@example.com",
    ascii "news:comp.infosystems.www.servers.unix", ascii "tel:+1-816-555-1212",
    ascii "telnet://192.0.2.16:80/", ascii "urn:oasis:names:specification:docbook:dtd:xml:4.1.2"],
    recompose (split s) = s := by decide +kernel
example : (c "ldap://[2001:db8::7]/c=GB?objectClass?one").query = some (ascii "objectClass?one") := by
  decide +kernel
example : parseAuthority (ascii "192.0.2.16:80") =
    some ⟨none, ascii "192.0.2.16", some (ascii "80")⟩ := by decide +kernel

-- §3, §4.1, §4.2: URI-reference validity
example : ∀ s ∈ [ascii "ftp://ftp.is.co.za/rfc/rfc1808.txt", ascii "ldap://[2001:db8::7]/c=GB?objectClass?one",
    ascii "mailto:John.Doe@example.com", ascii "news:comp.infosystems.www.servers.unix",
    ascii "tel:+1-816-555-1212", ascii "urn:oasis:names:specification:docbook:dtd:xml:4.1.2",
    ascii "foo://example.com:8042/over/there?name=ferret#nose", ascii "//g", ascii "./g:h", ascii "?y",
    ascii "#s", ascii "", ascii "g;x=1/../y", ascii "/a//b", ascii "http://h"],
    validUriReference s = true := by decide +kernel
example : ∀ s ∈ [ascii ":foo", ascii "a b", ascii "%zz", ascii "http://a@b@c/", ascii "http://[evil.com]/",
    ascii "1http:x", ascii "//a/b#c#d", ascii "http://h/\\x"],
    validUriReference s = false := by decide +kernel
example : validUriReference (ascii "g:h/:x") = true ∧ validPathNoscheme (ascii "a:b/c") = false ∧
    validPathRootless (ascii "a:b/c") = true ∧ validPathAbsolute (ascii "//x") = false := by decide +kernel

-- §3.2.2 hosts
example : validHost (ascii "[2001:db8::7]") = true := by decide +kernel
example : validIPv6 (ascii "::1") = true ∧ validIPv6 (ascii "::") = true ∧
    validIPv6 (ascii "1:2:3:4:5:6:7:8") = true ∧ validIPv6 (ascii "1:2:3:4:5:6:7::") = true ∧
    validIPv6 (ascii "::ffff:192.0.2.1") = true := by decide +kernel
example : validIPv6 (ascii "1:2:3:4:5:6:7:8:9") = false ∧ validIPv6 (ascii "1::2::3") = false ∧
    validIPv6 (ascii "1:2:3:4:5:6:7:8::") = false ∧ validIPv6 (ascii "12345::") = false ∧
    validIPv6 (ascii "::192.0.2.1:1") = false := by decide +kernel
example : validIPv4 (ascii "192.0.2.16") = true ∧ validIPv4 (ascii "255.255.255.255") = true := by
  decide +kernel
example : validIPv4 (ascii "256.1.1.1") = false ∧ validIPv4 (ascii "01.2.3.4") = false ∧
    validIPv4 (ascii "1.2.3") = false := by decide +kernel
example : validHost (ascii "[v7.fe80::a+en1]") = true ∧ validHost (ascii "[v.x]") = false := by
  decide +kernel
example : validHost (ascii "a@b") = false ∧ validHost (ascii "a%2") = false ∧
    validHost (ascii "ex%41mple.com") = true := by decide +kernel

-- §2.1, §6.2.2.1, §6.2.2.2 percent-encoding normalization
example : Pct.normalize (ascii "%7euser") = ascii "~user" := by decide +kernel
example : Pct.normalize (ascii "a%3ab") = ascii "a%3Ab" := by decide +kernel
example : Cslib.Encoding.PercentEncoding.encode (fun b => isUnreserved b) (ascii "a b/c") = ascii "a%20b%2Fc" := by decide +kernel
example : Cslib.Encoding.PercentEncoding.decode (ascii "%E2%82%AC") = some [0xE2, 0x82, 0xAC] := by decide +kernel
example : Cslib.Encoding.PercentEncoding.decode (ascii "%G1") = none ∧ Cslib.Encoding.PercentEncoding.decode (ascii "%4") = none := by decide +kernel

-- §6.2.2: the three normalizations make these equivalent
example : lowerAscii (ascii "eXAMPLE") = ascii "example" ∧
    removeDotSegments (Pct.normalize (ascii "/./b/../b/%63/%7bfoo%7d")) =
      Pct.normalize (ascii "/b/c/%7Bfoo%7D") := by decide +kernel

-- RFC 3987 §3.1: IRI to URI
example : iriToUri (ascii "http://résumé.example.org") = ascii "http://r%C3%A9sum%C3%A9.example.org" := by
  decide +kernel
example : validUtf8 (ascii "résumé") = true ∧ validUtf8 [0xC3] = false ∧ validUtf8 [0xC0, 0x80] = false ∧
    validUtf8 [0xED, 0xA0, 0x80] = false := by decide +kernel

-- RFC 3987 §2.2: IRI references (malformed UTF-8, excluded code points, ASCII a URI forbids,
-- `iprivate` outside the query) and the §3.1 image
example : validIriReference (ascii "http://résumé.example.org/") = true ∧
    validIriReference (ascii "http://ex.org/%41é?q=é") = true ∧
    validIriReference ((ascii "http://ex.org/?q=") ++ [0xEE, 0x80, 0x80]) = true := by decide +kernel
example : validIriReference [0x80] = false ∧ validIriReference (ascii "http://ex.org/a b") = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xEF, 0xBF, 0xBE]) = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xEE, 0x80, 0x80]) = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xC0, 0xAF]) = false := by decide +kernel
example : iriToUri (ascii "http://ex.org/%41é") = ascii "http://ex.org/%41%C3%A9" := by decide +kernel
-- supplementary planes: U+10300 (RFC 3987 §3.1 example), the range end U+D7FF and start U+E1000,
-- plane-15 private use in the query only, and the excluded U+FDD0, U+1FFFE and U+E0000
example : validIriReference
      ((ascii "http://ex.org/") ++ [0xF0, 0x90, 0x8C, 0x80, 0xED, 0x9F, 0xBF, 0xF3, 0xA1, 0x80, 0x80]) = true ∧
    validIriReference ((ascii "http://ex.org/?") ++ [0xF3, 0xB0, 0x80, 0x80]) = true ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xF3, 0xB0, 0x80, 0x80]) = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xEF, 0xB7, 0x90]) = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xF0, 0x9F, 0xBF, 0xBE]) = false ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xF3, 0xA0, 0x80, 0x80]) = false := by decide +kernel

-- §3.2.2 first-match-wins host reading
example : hostKind (ascii "1.2.3.4") = some .ipv4 ∧ hostKind (ascii "256.1.1.1") = some .regName ∧
    hostKind (ascii "[::1]") = some .ipLiteral ∧ hostKind (ascii "a b") = none := by decide +kernel

-- §4.3 absolute URIs, §5.1 bases, §2.5 component text, §3.2.2 + §6.2.2 host normalization
example : validAbsoluteUri (ascii "http://a/b?q") = true ∧ validAbsoluteUri (ascii "http://a/b#") = false ∧
    validAbsoluteUri (ascii "//a/b") = false := by decide +kernel
example : resolveChecked (ascii "http://a/b/c/d;p?q") (ascii "../g") = some (ascii "http://a/b/g") ∧
    resolveChecked (ascii "http://a/b#f") (ascii "g") = none ∧ resolveChecked (ascii "/a") (ascii "g") = none ∧
    resolveChecked (ascii "http://a/b/c/") (ascii "%2E%2E/g") = some (ascii "http://a/b/c/%2E%2E/g") ∧
    resolveChecked (ascii "http://a/b?q") [] = some (ascii "http://a/b?q") ∧
    resolveChecked (ascii "http://a/") (ascii "\\x") = none := by
  decide +kernel
example : Pct.encodeText (ascii "a:b/c") = ascii "a%3Ab%2Fc" ∧
    Pct.encodeText [0xC3, 0xA9] = ascii "%C3%A9" := by decide +kernel
example : Pct.normalizeHost (ascii "%4A%2f.ExAMPLE") = ascii "j%2F.example" ∧
    Pct.normalizeHost (ascii "WWW.Example.COM") = ascii "www.example.com" := by decide +kernel

-- range ends U+1FFFD, U+DFFFD and U+EFFFD accepted, the next code point U+EFFFE rejected
example : validIriReference
      ((ascii "http://ex.org/") ++ [0xF0, 0x9F, 0xBF, 0xBD, 0xF3, 0x9F, 0xBF, 0xBD]) = true ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xF3, 0xAF, 0xBF, 0xBD]) = true ∧
    validIriReference ((ascii "http://ex.org/") ++ [0xF3, 0xAF, 0xBF, 0xBE]) = false := by decide +kernel

-- RFC 4343 §2-§3: ASCII case folding leaves other octets alone; lookup matches either case, on the
-- same dotted structure (a trailing root `.` is a different string here)
example : dnsNameEq (ascii "ExAmple.COM") (ascii "example.com") = true ∧
    dnsNameEq (ascii "example.com") (ascii "EXAMPLE.COM") = true ∧
    dnsNameEq [0xC3, 0x89] [0xC3, 0xA9] = false ∧ dnsNameEq (ascii "a..B") (ascii "A..b") = true ∧
    dnsNameEq (ascii "example.com.") (ascii "example.com") = false := by decide +kernel
example : lowerAscii (ascii "WwW.ExAmPlE.CoM") = ascii "www.example.com" := by decide +kernel
example : lowerAscii [0xC3, 0x89, 0x5A] = [0xC3, 0x89, 0x7A] := by decide +kernel

end Rfc3986UriTest.Spec
