/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.ContentCoding
import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.Range
import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.HttpDate

/-!
# RFC examples and boundary cases for the specification layer

Every example is checked by the kernel (`decide +kernel`) or by `rfl`.
-/

set_option autoImplicit false

namespace HttpSemantics.Examples

open HttpSemantics Rfc9111Cache

/-! ## §12.4.2 qvalues -/

example : qvalue? cs!"0" = some 0 := by decide +kernel
example : qvalue? cs!"0." = some 0 := by decide +kernel
example : qvalue? cs!"0.5" = some 500 := by decide +kernel
example : qvalue? cs!"0.001" = some 1 := by decide +kernel
example : qvalue? cs!"1" = some 1000 := by decide +kernel
example : qvalue? cs!"1.000" = some 1000 := by decide +kernel
-- More than three decimals, above 1, signs, exponents and whitespace are not qvalues.
example : qvalue? cs!"0.0001" = none := by decide +kernel
example : qvalue? cs!"1.001" = none := by decide +kernel
example : qvalue? cs!"2" = none := by decide +kernel
example : qvalue? cs!"-0" = none := by decide +kernel
example : qvalue? cs!"1e-1" = none := by decide +kernel
example : qvalue? cs!" 0.5" = none := by decide +kernel
example : qvalue? cs!".5" = none := by decide +kernel

/-! ## §12.5.3 Accept-Encoding (the RFC's examples) -/

example : parseAcceptEncoding cs!"compress, gzip" =
    some [⟨cs!"compress", 1000⟩, ⟨cs!"gzip", 1000⟩] := by decide +kernel
example : parseAcceptEncoding cs!"" = some [] := by decide +kernel
-- An empty field value: no content coding is wanted, identity stays acceptable.
example : codingAcceptable [] cs!"gzip" = false := by decide +kernel
example : identityAcceptable [] = true := by decide +kernel
example : parseAcceptEncoding cs!"*" = some [⟨['*'], 1000⟩] := by decide +kernel
example : parseAcceptEncoding cs!"compress;q=0.5, gzip;q=1.0" =
    some [⟨cs!"compress", 500⟩, ⟨cs!"gzip", 1000⟩] := by decide +kernel
example : parseAcceptEncoding cs!"gzip;q=1.0, identity; q=0.5, *;q=0" =
    some [⟨cs!"gzip", 1000⟩, ⟨cs!"identity", 500⟩, ⟨['*'], 0⟩] := by decide +kernel
-- §5.6.1.2: empty list elements are ignored; "Q" is the same parameter as "q".
example : parseAcceptEncoding cs!"gzip, ,br" =
    some [⟨cs!"gzip", 1000⟩, ⟨cs!"br", 1000⟩] := by decide +kernel
example : parseAcceptEncoding cs!"gzip;Q=0" = some [⟨cs!"gzip", 0⟩] := by decide +kernel
-- Rule 3 and the wildcard.
example : codingAcceptable [⟨cs!"gzip", 0⟩] cs!"gzip" = false := by decide +kernel
example : codingAcceptable [⟨['*'], 1000⟩] cs!"br" = true := by decide +kernel
example : codingAcceptable [⟨cs!"gzip", 1000⟩, ⟨['*'], 0⟩] cs!"br" = false := by
  decide +kernel
example : codingAcceptable [⟨cs!"gzip", 500⟩] cs!"GZIP" = true := by decide +kernel
-- Rule 2: identity unless excluded.
example : identityAcceptable [] = true := by decide +kernel
example : identityAcceptable [⟨['*'], 0⟩] = false := by decide +kernel
example : identityAcceptable [⟨cs!"identity", 500⟩, ⟨['*'], 0⟩] = true := by decide +kernel

/-! ## §14.1.2 byte ranges (the RFC's examples, representation length 10000) -/

example : parseRange? cs!"bytes=0-499" = some [.int 0 (some 499)] := by decide +kernel
example : parseRange? cs!"bytes=-500" = some [.suffix 500] := by decide +kernel
example : parseRange? cs!"bytes=9500-" = some [.int 9500 none] := by decide +kernel
example : parseRange? cs!"bytes=0-0,-1" = some [.int 0 (some 0), .suffix 1] := by
  decide +kernel
-- Whitespace after "=" (verified erratum 7306 adds OWS to `ranges-specifier`).
example : parseRange? cs!"bytes= 0-999, 4500-5499, -1000" =
    some [.int 0 (some 999), .int 4500 (some 5499), .suffix 1000] := by decide +kernel
example : parseRange? cs!"Bytes=500-600,601-999" =
    some [.int 500 (some 600), .int 601 (some 999)] := by decide +kernel
example : (ByteRangeSpec.suffix 500).resolve 10000 = some (9500, 9999) := by decide +kernel
example : (ByteRangeSpec.int 9500 none).resolve 10000 = some (9500, 9999) := by decide +kernel
example : (ByteRangeSpec.int 0 (some 20000)).resolve 10000 = some (0, 9999) := by decide +kernel
example : (ByteRangeSpec.suffix 20000).resolve 10000 = some (0, 9999) := by decide +kernel
-- Unsatisfiable and invalid range-specs.
example : (ByteRangeSpec.int 10000 none).resolve 10000 = none := by decide +kernel
example : (ByteRangeSpec.suffix 0).resolve 10000 = none := by decide +kernel
example : parseRange? cs!"bytes=5-4" = none := by decide +kernel
example : parseRange? cs!"bytes=" = none := by decide +kernel
-- §14.1.2: no integer overflow at any size.
example : parseRange? cs!"bytes=0-99999999999999999999999" =
    some [.int 0 (some 99999999999999999999999)] := by decide +kernel

/-! ## §14.4 Content-Range (the RFC's examples) -/

example : parseContentRange? cs!"bytes 42-1233/1234" = some (.resp 42 1233 (some 1234)) := by
  decide +kernel
example : parseContentRange? cs!"bytes 42-1233/*" = some (.resp 42 1233 none) := by
  decide +kernel
example : parseContentRange? cs!"bytes */1234" = some (.unsatisfied 1234) := by decide +kernel
example : (ContentRange.resp 42 1233 (some 1234)).valid = true := by decide +kernel
example : (ContentRange.resp 5 10 (some 8)).valid = false := by decide +kernel
example : (ContentRange.resp 5 10 (some 10)).valid = false := by decide +kernel
example : parseContentRange? cs!"bytes */*" = none := by decide +kernel

-- §8.4.1.1: `x-gzip` is equivalent to `gzip`, so `x-gzip;q=0` excludes gzip even with a
-- wildcard, and a queried `X-GZIP` matches a listed `gzip`.
example : (parseAcceptEncoding cs!"x-gzip;q=0, *;q=1").map (codingAcceptable · cs!"gzip") =
      some false ∧
    (parseAcceptEncoding cs!"gzip").map (codingAcceptable · cs!"X-GZIP") = some true ∧
    (parseAcceptEncoding cs!"x-compress").map (codingAcceptable · cs!"compress") = some true := by
  decide +kernel

/-! ## §8.4 Content-Encoding -/

example : ContentCoding.parse? [cs!"gzip"] = some [cs!"gzip"] := by decide +kernel
example : ContentCoding.parse? [cs!"X-GZIP, br"] = some [cs!"gzip", cs!"br"] := by
  decide +kernel
example : ContentCoding.parse? [cs!"gzip", cs!"br"] = some [cs!"gzip", cs!"br"] := by
  decide +kernel
example : ContentCoding.parse? [cs!"gzip;q=1"] = none := by decide +kernel

-- Toy codings on naturals: `a` adds one, `b` doubles. Applying them in different orders
-- gives different results, decoding undoes encoding, and an odd value fails the `b` decoder.
example : ContentCoding.encodeChain (fun c x => if c = cs!"a" then x + 1
      else if c = cs!"b" then x * 2 else x) [cs!"a", cs!"b"] 5 = 12 ∧
    ContentCoding.encodeChain (fun c x => if c = cs!"a" then x + 1
      else if c = cs!"b" then x * 2 else x) [cs!"b", cs!"a"] 5 = 11 := by decide +kernel
example : ContentCoding.decodeChain (fun c y => if c = cs!"a" then some (y - 1)
      else if c = cs!"b" then (if y % 2 = 0 then some (y / 2) else none) else none)
    [cs!"a", cs!"b"]
    (ContentCoding.encodeChain (fun c x => if c = cs!"a" then x + 1
      else if c = cs!"b" then x * 2 else x) [cs!"a", cs!"b"] 5) = some 5 := by
  decide +kernel
example : ContentCoding.decodeChain (fun c y => if c = cs!"a" then some (y - 1)
      else if c = cs!"b" then (if y % 2 = 0 then some (y / 2) else none) else none)
    [cs!"b"] 3 = none := by decide +kernel

/-! ## §5.6.7 HTTP-date and §10.2.3 Retry-After -/

example : HttpDate.imfFixdate ⟨6, 6, 11, 1994, 8, 49, 37⟩ = cs!"Sun, 06 Nov 1994 08:49:37 GMT" := by
  decide +kernel
example : HttpDate.rfc850Date ⟨6, 6, 11, 94, 8, 49, 37⟩ = cs!"Sunday, 06-Nov-94 08:49:37 GMT" := by
  decide +kernel
example : HttpDate.asctimeDate ⟨6, 6, 11, 1994, 8, 49, 37⟩ = cs!"Sun Nov  6 08:49:37 1994" := by
  decide +kernel
example : HttpDate.instant ⟨6, 6, 11, 1994, 8, 49, 37⟩ = 784111777 := by decide +kernel
-- Month 0 has no name and cannot alias January.
example : HttpDate.imfFixdate ⟨6, 1, 0, 1995, 0, 0, 0⟩ = cs!"Sun, 01  1995 00:00:00 GMT" ∧
    HttpDate.imfFixdate ⟨6, 1, 1, 1995, 0, 0, 0⟩ = cs!"Sun, 01 Jan 1995 00:00:00 GMT" := by
  decide +kernel
-- Over-width fields keep all their digits and cannot alias the valid example.
example : HttpDate.imfFixdate ⟨6, 106, 11, 11994, 8, 49, 37⟩ =
    cs!"Sun, 106 Nov 11994 08:49:37 GMT" := by decide +kernel
-- RFC 850 two-digit years: the candidate year 2094 is kept when its instant is exactly the
-- horizon, and pushed a century into the past one second beyond it.
example : HttpDate.rfc850Year ⟨6, 6, 11, 94, 8, 49, 37⟩ 2026
    (HttpDate.instantIn ⟨6, 6, 11, 94, 8, 49, 37⟩ 2094) = 2094 := by decide +kernel
example : HttpDate.rfc850Year ⟨6, 6, 11, 94, 8, 49, 37⟩ 2026
    (HttpDate.instantIn ⟨6, 6, 11, 94, 8, 49, 37⟩ 2094 - 1) = 1994 := by decide +kernel
example : HttpDate.asctimeDate ⟨6, 16, 11, 1994, 8, 49, 37⟩ = cs!"Sun Nov  16 08:49:37 1994" := by
  decide +kernel
example : (HttpDate.Fields.valid ⟨6, 6, 11, 1994, 8, 49, 37⟩) = true := by decide +kernel
example : HttpDate.instant ⟨4, 31, 12, 1999, 23, 59, 59⟩ = 946684799 := by decide +kernel
-- The leap second 23:59:60 is valid; the POSIX-style `instant` gives it the value of the next
-- day's 00:00:00 (a lossy abstraction of UTC).
example : HttpDate.Fields.valid ⟨5, 31, 12, 2016, 23, 59, 60⟩ = true ∧
    HttpDate.instant ⟨5, 31, 12, 2016, 23, 59, 60⟩ = 1483228800 ∧
    HttpDate.instant ⟨6, 1, 1, 2017, 0, 0, 0⟩ = 1483228800 := by decide +kernel
-- RFC 5322 §3.3: the day name must be the one the date implies (6 November 1994 was a Sunday).
example : HttpDate.Fields.valid ⟨0, 6, 11, 1994, 8, 49, 37⟩ = false := by decide +kernel
example : HttpDate.timeValid 8 49 60 = false := by decide +kernel
example : (HttpDate.Fields.valid ⟨0, 29, 2, 2023, 0, 0, 0⟩) = false := by decide +kernel
example : (HttpDate.Fields.valid ⟨3, 29, 2, 2024, 0, 0, 0⟩) = true := by decide +kernel
example : HttpDate.civilOf 1781524800 = (2026, 6, 15, 43200) := by decide +kernel
-- Instants and years before the epoch.
example : HttpDate.civilOf 0 = (1970, 1, 1, 0) := by decide +kernel
example : HttpDate.civilOf (-1) = (1969, 12, 31, 86399) := by decide +kernel
example : HttpDate.civilOf (-100) = (1969, 12, 31, 86300) := by decide +kernel
example : HttpDate.civilOf (-86400) = (1969, 12, 31, 0) := by decide +kernel
example : HttpDate.daysFromCivil 1969 12 31 = -1 := by decide +kernel
example : HttpDate.daysFromCivil 1900 1 1 = -25567 := by decide +kernel
example : HttpDate.daysFromCivil 0 3 1 = -719468 := by decide +kernel
example : HttpDate.civilOf (HttpDate.daysFromCivil 0 3 1 * 86400) = (0, 3, 1, 0) := by
  decide +kernel
example : HttpDate.civilOf (HttpDate.daysFromCivil (-1) 12 31 * 86400 + 5) = (-1, 12, 31, 5) := by
  decide +kernel
example : HttpDate.civilOf (HttpDate.daysFromCivil (-400) 2 29 * 86400) = (-400, 2, 29, 0) := by
  decide +kernel
-- RFC 5322 §3.3: the year is 1900 or later.
example : (HttpDate.Fields.valid ⟨0, 31, 12, 1899, 0, 0, 0⟩) = false := by decide +kernel
example : (HttpDate.Fields.valid ⟨0, 1, 1, 1900, 0, 0, 0⟩) = true := by decide +kernel
example : HttpDate.delaySeconds? cs!"120" = some 120 := by decide +kernel
example : HttpDate.delaySeconds? cs!"1.5" = none := by decide +kernel

end HttpSemantics.Examples
