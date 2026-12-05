/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Message
import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Hostname
import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.SvcbText

/-!
# RFC 9460 Appendix D test vectors
-/

namespace DnsWire.Examples
open DnsWire DnsWire.Svcb

/-- `foo.example.com.` -/
def fooCom : Name := [b!"foo", b!"example", b!"com"]
/-- `foo.example.org.` -/
def fooOrg : Name := [b!"foo", b!"example", b!"org"]

/-- Figure 2: AliasMode. -/
example : rdata 0 fooCom [] = [0, 0, 3] ++ b!"foo" ++ [7] ++ b!"example" ++ [3] ++
    b!"com" ++ [0] := by decide

/-- Figure 4: `port=53`. -/
def fig4 : Bytes := [0x00, 0x03, 0x00, 0x02, 0x00, 0x35]
example : rdata 16 fooCom [⟨3, [0, 0x35]⟩] = [0, 16] ++ encodeName fooCom ++ fig4 := by decide
example : wireOk fig4 = true := by decide
example : paramText (b!"port") (b!"53") = some ⟨3, [0, 0x35]⟩ := by decide

/-- Figures 5 and 6: a generic key, unquoted and quoted with a decimal escape. -/
example : paramText (b!"key667") (b!"hello") = some ⟨667, b!"hello"⟩ := by decide
example : paramText (b!"key667") (b!"\"hello\\210qoo\"") =
    some ⟨667, b!"hello" ++ [0xd2] ++ b!"qoo"⟩ := by decide
example : encodeParams [⟨667, b!"hello"⟩] = [0x02, 0x9b, 0x00, 0x05] ++ b!"hello" := by
  decide

/-- Figure 7: two IPv6 hints. -/
def fig7 : Bytes := [0x00, 0x06, 0x00, 0x20,
  0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01,
  0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x53, 0, 0x01]
example : wireOk fig7 = true := by decide

/-- Figure 9: keys in any order in presentation format, sorted on the wire. -/
def fig9 : Bytes := [0x00, 0x00, 0x00, 0x04, 0x00, 0x01, 0x00, 0x04,
  0x00, 0x01, 0x00, 0x09, 0x02] ++ b!"h2" ++ [0x05] ++ b!"h3-19" ++
  [0x00, 0x04, 0x00, 0x04, 0xc0, 0x00, 0x02, 0x01]
example : wireOk fig9 = true := by decide
example : (params fig9).map selfConsistent = some true := by decide
/-- Figure 9's presentation order (`alpn`, `mandatory`, `ipv4hint`), sorted by `sortParams` and
serialized by `paramsWire`. -/
example : (([paramText (b!"alpn") (b!"h2,h3-19"),
    paramText (b!"mandatory") (b!"ipv4hint,alpn"),
    paramText (b!"ipv4hint") (b!"192.0.2.1")].mapM id).bind sortParams).bind paramsWire =
    some fig9 := by
  decide
/-- The same key twice in presentation format is rejected (Figure 11's error). -/
example : sortParams [⟨123, b!"abc"⟩, ⟨1, [2] ++ b!"h2"⟩, ⟨123, b!"def"⟩] = none := by decide

/-- Figure 10: an escaped comma and an escaped backslash, in both presentation forms. -/
def fig10 : Bytes := [0x00, 0x01, 0x00, 0x0c, 0x08] ++ b!"f\\oo,bar" ++ [0x02] ++ b!"h2"
example : (paramText (b!"alpn") (b!"\"f\\\\\\\\oo\\\\,bar,h2\"")).map
    (encodeParams [·]) = some fig10 := by decide
example : (paramText (b!"alpn") (b!"f\\\\\\092oo\\092,bar,h2")).map
    (encodeParams [·]) = some fig10 := by decide
example : wireOk fig10 = true := by decide

/-- Figure 11: the same key twice. -/
example : wellFormed [⟨123, b!"abc"⟩, ⟨123, b!"def"⟩] = false := by decide
/-- Figure 12: values that must not be empty. -/
example : [0, 1, 3, 4, 6].all (fun k => valueOk k []) = false := by decide
example : [0, 1, 3, 4, 6].any (fun k => valueOk k []) = false := by decide
/-- Figure 13: `no-default-alpn` must be empty. -/
example : valueOk Key.noDefaultAlpn (b!"abc") = false := by decide
/-- Figure 14: a mandatory key that is absent. -/
example : selfConsistent [⟨0, [0, 123]⟩] = false := by decide
/-- Figure 15: `mandatory` in its own list. -/
example : valueOk Key.mandatory [0, 0] = false := by decide
/-- Figure 16: the same key twice in the mandatory list. -/
example : paramText (b!"mandatory") (b!"key123,key123") = none := by decide
/-- §2.1 and §7.1.1: in the `keyNNNNN` form the decoded value is the wire value, for registered
numbers too, and escapes are allowed. -/
example : paramText (b!"key1") (b!"\\002h2") = some ⟨1, [2] ++ b!"h2"⟩ ∧
    paramText (b!"key3") (b!"\\000\\053") = some ⟨3, [0, 53]⟩ ∧
    paramText (b!"alpn") (b!"\\002h2") = some ⟨1, [3, 2] ++ b!"h2"⟩ := by decide
/-- §8: `mandatory` must not list itself, by name or as `key0`. -/
example : paramText (b!"mandatory") (b!"mandatory") = none ∧
    paramText (b!"mandatory") (b!"alpn,key0") = none := by decide
example : valueOk Key.mandatory [0, 123, 0, 123] = false := by decide
/-- Appendix A grammar: whitespace only inside quotes, no empty unquoted value, no unescaped `"`,
`;`, `(` or `)`. -/
example : valueText [] = none ∧ valueText (b!"\"\"") = some [] ∧
    valueText (b!"a b") = none ∧ valueText (b!"\"a b\"") = some (b!"a b") ∧
    valueText (b!"\"a\\ b\"") = some (b!"a b") ∧ valueText (b!"a\\ b") = none ∧
    valueText (b!"\"a\"b\"") = none ∧ valueText (b!"a;b") = none ∧
    valueText (b!"a\\;b") = some (b!"a;b") ∧ valueText (b!"\\256") = none := by decide
/-- §7.2, §7.3, §8: these values must not contain escapes; quoting is allowed. -/
example : paramText (b!"port") (b!"\\053") = none ∧
    paramText (b!"port") (b!"\"53\"") = some ⟨3, [0, 53]⟩ ∧
    paramText (b!"ipv4hint") (b!"192.0.2.\\049") = none ∧
    paramText (b!"mandatory") (b!"\\097lpn") = none ∧
    paramText (b!"alpn") (b!"h\\050") = some ⟨1, [2] ++ b!"h2"⟩ := by decide
/-- §7.1.1: `no-default-alpn` without `alpn` is not self-consistent. -/
example : selfConsistent [⟨2, []⟩] = false := by decide
example : selfConsistent [⟨1, [2] ++ b!"h2"⟩, ⟨2, []⟩] = true := by decide

/-- The wire domain: key 65535 is "Invalid key" (§14.3.2) and is rejected on the wire, in a
`mandatory` list and in presentation format; a key or length that does not fit two octets is not
serialized. -/
example : wireOk [0xff, 0xff, 0, 0] = false ∧ wireOk [0xff, 0xfe, 0, 0] = true ∧
    wellFormed [⟨65536, []⟩] = false ∧ paramsWire [⟨65536, []⟩] = none ∧
    paramsWire [⟨65535, []⟩] = none ∧ mandatoryOk [0xff, 0xff] = false ∧
    keyOfText (b!"key65535") = none ∧ keyOfText (b!"key65534") = some 65534 := by decide
/-- A value of 65536 octets does not fit the length field. -/
example (v : Bytes) (h : 65536 ≤ v.length) : paramsWire [⟨667, v⟩] = none := by
  simp [paramsWire, Param.Valid]; omega
/-- §2.2: the whole SvcParams field is smaller than 65535 octets: one parameter with a 65530-octet
value (65534 octets in all) is serialized, one with 65531 octets (65535 in all) is not, and wire
data of 65535 octets is malformed. -/
example (v : Bytes) (h : v.length = 65530) : (paramsWire [⟨667, v⟩]).isSome := by
  simp [paramsWire, Param.Valid, encodeParams, encodeParam, length_u16, h]
example (v : Bytes) (h : v.length = 65531) : paramsWire [⟨667, v⟩] = none := by
  simp [paramsWire, Param.Valid, encodeParams, encodeParam, length_u16, h]
example (w : Bytes) (h : 65535 ≤ w.length) : wireOk w = false := by
  simp [wireOk]; omega

/-- §7.3 with RFC 4001: IPv4 hints in standard dotted-decimal form, without leading zeros. -/
example : paramText (b!"ipv4hint") (b!"192.000.002.001") = none ∧
    paramText (b!"ipv4hint") (b!"192.0.2.01") = none ∧
    paramText (b!"ipv4hint") (b!"192.0.2.0") = some ⟨4, [192, 0, 2, 0]⟩ ∧
    paramText (b!"ipv4hint") (b!"10.100.200.255") = some ⟨4, [10, 100, 200, 255]⟩ := by decide

/-! ## Scale (executed by `#guard`)

Regressions for the parsers' cost. The executable forms (`@[csimp]`, COVERAGE.md "Cost") are tail
recursive and linear in the input; these inputs made the list-length scans quadratic. -/

/-- 21,842 `h2` alpn-ids: an `alpn` value of 65,526 octets. -/
def manyAlpnIds : Bytes := (List.replicate 21842 ([2] ++ b!"h2")).flatten

#guard (alpnIds manyAlpnIds.length manyAlpnIds).map List.length == some 21842
#guard wireOk ([0, 1] ++ u16 manyAlpnIds.length ++ manyAlpnIds)

/-- 16,383 zero-length SvcParam headers with the same key: 65,532 octets, which parse but are not
well formed (keys must increase). -/
def sameKeyHeaders : Bytes := (List.replicate 16383 [0, 7, 0, 0]).flatten

#guard (params sameKeyHeaders).map List.length == some 16383
#guard !wireOk sameKeyHeaders

/-- 16,383 zero-length SvcParams with keys 7 to 16389: well formed. -/
def increasingHeaders : Bytes := ((List.range 16383).map fun i => u16 (i + 7) ++ [0, 0]).flatten

#guard wireOk increasingHeaders

/-- A `mandatory` list of 8,191 keys, each present. -/
def manyMandatory : List Param :=
  ⟨0, ((List.range 8191).map fun i => u16 (i + 7)).flatten⟩ ::
    (List.range 8191).map fun i => ⟨i + 7, []⟩

#guard wellFormed manyMandatory && selfConsistent manyMandatory
#guard !selfConsistent (manyMandatory.take 8191)

-- 16,383 SvcParams in decreasing key order sort into increasing order.
#guard (sortParams ((List.range 16383).reverse.map fun i => ⟨i, []⟩)).map (·.map (·.key)) ==
  some (List.range 16383)

/-- A presentation `mandatory` value listing 10,000 keys in decreasing order, and a value of
30,000 `\DDD` escapes. -/
def manyKeysText : Bytes := ([46].intercalate ((List.range 10000).reverse.map fun i =>
  b!"key" ++ (toString (i + 7)).toUTF8.toList)).map fun c => if c = 46 then 44 else c

#guard (valueWire Key.mandatory manyKeysText).map List.length == some 20000
#guard (valueText (List.replicate 30000 (b!"\\097")).flatten).map List.length == some 30000

-- `decimal` saturates, so a port written with 60,000 leading zeros costs linear time.
#guard paramText (b!"port") (List.replicate 60000 48 ++ b!"53") == some ⟨3, [0, 0x35]⟩

end DnsWire.Examples
