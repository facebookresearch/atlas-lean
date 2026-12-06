/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9421HttpSig.Spec

/-!
# RFC 9421 and RFC 9530 examples

RFC 9421 §2.1.1–§2.1.4, §2.2.8, §2.3, §2.4, Figure 1 (§2.5) and Appendix B.2.6, the §2.5 errors,
and RFC 9530 Appendix D and B.2. SHA-256 is opaque, so a digest is supplied from the RFC. Every
check is `decide +kernel` or `decide`.
-/

namespace Rfc9421Test

open StructuredFields Rfc9421.HttpSig

/-- A String identifier without parameters, with an empty value (for `sigParams`). -/
def bare (s : String) : Component := Component.plain (octets s) []

/-- The component named `name` with parameters `ps` and value `value`. -/
def comp (name : String) (ps : Params) (value : String) : Component :=
  ⟨⟨.string (octets name), ps⟩, octets value⟩

/-- A Boolean flag parameter, `;k`. -/
def flag (k : String) : Key × BareItem := (octets k, .boolean true)

/-- A String parameter, `;k="v"`. -/
def strParam (k v : String) : Key × BareItem := (octets k, .string (octets v))

/-- The signature parameters of §2.3. -/
def params23 : Params :=
  [(octets "keyid", .string (octets "test-key-rsa-pss")), (octets "alg", .string (octets "rsa-pss-sha512")),
   (octets "created", .integer 1618884475), (octets "expires", .integer 1618884775)]

/-- §2.3 example of a signature parameters value. -/
example : sigParams (["@target-uri", "@authority", "date", "cache-control"].map bare) params23 =
    some (octets ("(\"@target-uri\" \"@authority\" \"date\" \"cache-control\");keyid=\"test-key-rsa-pss\";" ++
      "alg=\"rsa-pss-sha512\";created=1618884475;expires=1618884775")) := by
  decide +kernel

/-- RFC 8941 serialization fails on a 16-digit Integer, a String with LF, an uppercase key and a
Token starting with a digit, so no signature base exists for them. -/
example : sigParams [bare "date"] [(octets "created", .integer 1000000000000000)] = none ∧
    sigParams [bare "date"] [(octets "keyid", .string [0x0a])] = none ∧
    sigParams [bare "date"] [(octets "Created", .integer 1)] = none ∧
    sigParams [bare "date"] [(octets "alg", .token (octets "1a"))] = none ∧
    signatureBase [⟨⟨.string (octets "date"), [(octets "Key", .boolean true)]⟩, []⟩] [] = none := by
  decide +kernel

/-- The request of §2.5 and Appendix B.2 (`POST /foo?param=Value&Pet=dog`, `Host: example.com`). -/
def testRequest : Request := ⟨octets "POST", octets "https", octets "example.com", octets "/foo"⟩

/-- A field component without parameters. -/
def field (name value : String) : Component := Component.plain (octets name) (octets value)

/-- A derived component of the test request (empty when undefined). -/
def der (name : String) : Component := (derived testRequest (octets name)).getD (bare name)

/-- The component `c` of the request a response answers: `c` with the `req` flag (§2.4). -/
def fromReq (c : Component) : Component := ⟨⟨c.id.bare, c.id.params ++ [flag "req"]⟩, c.value⟩

/-- Figure 1 (§2.5). -/
example : signatureBase
    [der "@method", der "@authority", der "@path",
     field "content-digest"
       ("sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+" ++
         "AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:"),
     field "content-length" "18", field "content-type" "application/json"]
    [(octets "created", .integer 1618884473), (octets "keyid", .string (octets "test-key-rsa-pss"))] =
    some (octets ("\"@method\": POST\n\"@authority\": example.com\n\"@path\": /foo\n" ++
     "\"content-digest\": sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+" ++
     "AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:\n" ++
     "\"content-length\": 18\n\"content-type\": application/json\n" ++
     "\"@signature-params\": (\"@method\" \"@authority\" \"@path\" \"content-digest\" " ++
     "\"content-length\" \"content-type\");created=1618884473;keyid=\"test-key-rsa-pss\"")) := by
  decide +kernel

/-- Appendix B.2.6 (Ed25519). -/
example : signatureBase
    [field "date" "Tue, 20 Apr 2021 02:07:55 GMT", der "@method", der "@path", der "@authority",
     field "content-type" "application/json", field "content-length" "18"]
    [(octets "created", .integer 1618884473), (octets "keyid", .string (octets "test-key-ed25519"))] =
    some (octets ("\"date\": Tue, 20 Apr 2021 02:07:55 GMT\n\"@method\": POST\n\"@path\": /foo\n" ++
     "\"@authority\": example.com\n\"content-type\": application/json\n\"content-length\": 18\n" ++
     "\"@signature-params\": (\"date\" \"@method\" \"@path\" \"@authority\" \"content-type\" " ++
     "\"content-length\");created=1618884473;keyid=\"test-key-ed25519\"")) := by
  decide +kernel

/-- Reordering the covered components reorders both the lines and the `@signature-params` list. -/
example : signatureBase [field "a" "1", field "b" "2"] [] =
      some (octets "\"a\": 1\n\"b\": 2\n\"@signature-params\": (\"a\" \"b\")") ∧
    signatureBase [field "b" "2", field "a" "1"] [] =
      some (octets "\"b\": 2\n\"a\": 1\n\"@signature-params\": (\"b\" \"a\")") := by
  decide +kernel

/-- §2.2.3, §2.2.4, §2.2.6 normalization. -/
example : normAuthority (octets "https") (octets "WWW.Example.com:443") = octets "www.example.com" ∧
    normAuthority (octets "http") (octets "example.com:8080") = octets "example.com:8080" ∧
    normAuthority (octets "HTTPS") (octets "EXAMPLE.com:") = octets "example.com" ∧
    derivedValue ⟨octets "get", octets "HTTP", octets "a", []⟩ (octets "@scheme") = some (octets "http") ∧
    derivedValue ⟨octets "get", octets "http", octets "a", []⟩ (octets "@path") = some [0x2f] ∧
    derivedValue ⟨octets "get", octets "http", octets "a", []⟩ (octets "@method") = some (octets "get") := by
  decide +kernel

/-- §2.2 characters: printable and inner spaces pass; a tab, an LF and edge spaces fail. -/
example : derivedCharsOk (octets "GET") = true ∧ derivedCharsOk (octets "/a b") = true ∧
    derivedCharsOk (octets "GE\tT") = false ∧ derivedCharsOk (octets "a\nb") = false ∧
    derivedCharsOk (octets " a") = false ∧ derivedCharsOk (octets "a ") = false := by
  decide +kernel

/-- §2.2 in the checked base: a derived value that is a TAB, or that starts or ends with a space,
leaves no checked base; an inner space is kept. -/
example : checkedBase .request [Component.plain (octets "@method") [0x09]] [] = none ∧
    checkedBase .request [comp "@method" [] " GET"] [] = none ∧
    checkedBase .request [comp "@method" [] "GET "] [] = none ∧
    checkedBase .request [comp "@path" [] "/a b"] [] =
      some (octets "\"@path\": /a b\n\"@signature-params\": (\"@path\")") := by
  decide +kernel

/-- RFC 9110 §5.5 field values: an inner HTAB, the empty value and `obs-text` are field values; a
leading or trailing space or HTAB, a NUL and a CR are not. A field value with a leading space or a
NUL leaves no checked base. -/
example : fieldValueOk (octets "a\tb") = true ∧ fieldValueOk [] = true ∧
    fieldValueOk [0x61, 0xe9] = true ∧ fieldValueOk (octets " a") = false ∧
    fieldValueOk (octets "a ") = false ∧ fieldValueOk (octets "\ta") = false ∧
    fieldValueOk [0x61, 0x00, 0x62] = false ∧ fieldValueOk (octets "a\rb") = false ∧
    checkedBase .request [comp "x-a" [] " x"] [] = none ∧
    checkedBase .request [Component.plain (octets "x-a") [0x61, 0x00]] [] = none := by
  decide +kernel

/-- Percent-encoding and leading-zero ports are outside `normAuthority`: `%65` is kept, not decoded
to `e`, and `:0443` is kept. -/
example : normAuthority (octets "https") (octets "%65xample.com") = octets "%65xample.com" ∧
    normAuthority (octets "https") (octets "example.com:0443") = octets "example.com:0443" ∧
    portCanonical (octets "example.com:0443") = false ∧ portCanonical (octets "example.com:443") = true ∧
    portCanonical (octets "0a.example") = true ∧ portCanonical (octets "[2001:db8::1]") = false ∧
    portCanonical (octets "a:01") = false := by
  decide +kernel

/-- §2.5 step 4: ASCII passes, an octet above `0x7F` does not. -/
example : asciiOk (octets "GET /a") = true ∧ asciiOk [0x2f, 0x63, 0x61, 0x66, 0xe9] = false := by
  decide

/-- §2.5: a repeated identifier, a covered `@signature-params` (with or without parameters), a
derived component name RFC 9421 does not register, a non-String identifier, or a newline in a
value. -/
example : baseOk .request [field "@method" "GET", field "@method" "GET"] = false ∧
    baseOk .request [field "@signature-params" "x"] = false ∧
    baseOk .request [comp "@signature-params" [strParam "key" "x"] "x"] = false ∧
    baseOk .request [field "@signature-paramsx" "x"] = false ∧
    baseOk .request [field "@foo" "x"] = false ∧
    baseOk .request [⟨⟨.token (octets "date"), []⟩, octets "x"⟩] = false ∧
    baseOk .request [field "x-a" "1\n\"@method\": GET"] = false ∧
    baseOk .request [field "@method" "GET", field "@path" "/"] = true := by
  decide +kernel

/-- The covered components and signature parameters of Figure 1. -/
def fig1 : List Component × Params :=
  ([der "@method", der "@authority", der "@path",
    field "content-digest"
      ("sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+" ++
        "AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:"),
    field "content-length" "18", field "content-type" "application/json"],
   [(octets "created", .integer 1618884473), (octets "keyid", .string (octets "test-key-rsa-pss"))])

/-- The checked base of Figure 1, a request signature, is its signature base. -/
example : checkedBase .request fig1.1 fig1.2 = signatureBase fig1.1 fig1.2 ∧
    (checkedBase .request fig1.1 fig1.2).isSome = true := by
  decide +kernel

/-- §2.5 errors leave no checked base: a repeated identifier, a value that would inject a line, a
non-ASCII value (step 4), a covered `@signature-params`, an uppercase or invalid field name, and a
`created` parameter that is not an Integer. -/
example : checkedBase .request [field "@method" "GET", field "@method" "GET"] [] = none ∧
    checkedBase .request [field "x-a" "1\n\"@method\": GET"] [] = none ∧
    checkedBase .request [Component.plain (octets "x-a") [0xe9]] [] = none ∧
    checkedBase .request [field "@signature-params" "x"] [] = none ∧
    checkedBase .request [field "Date" "x"] [] = none ∧ checkedBase .request [field "a b" "x"] [] = none ∧
    checkedBase .request [field "date" "x"] [(octets "created", .boolean true)] = none := by
  decide +kernel

/-- §2.5 step 2.5, component identifier parameters: an unknown parameter (`"@method";bogus`,
`"date";bogus`), a repeated one (`"date";tr;tr`, `"@query-param";name="a";name="a"`), one that
does not apply to the component (`"@method";sf`, `"@method";key="a"`, `"date";name="a"`, and
`"@status";req` in a response), one of the wrong type (`"date";sf="x"`, the Token
`"example-dict";key=a`, `"example-dict";key="A"`, which names no Dictionary member key, and
`"@query-param";name=1`), incompatible ones (`"example-dict";bs;sf`, `"example-dict";bs;key="a"`),
and `@query-param` without its REQUIRED `name` leave no checked base. -/
example : checkedBase .request [comp "@method" [flag "bogus"] "POST"] [] = none ∧
    checkedBase .request [comp "date" [flag "bogus"] "x"] [] = none ∧
    checkedBase .request [comp "date" [flag "tr", flag "tr"] "x"] [] = none ∧
    checkedBase .request [comp "@query-param" [strParam "name" "a", strParam "name" "a"] "1"] [] =
      none ∧
    checkedBase .request [comp "@method" [flag "sf"] "POST"] [] = none ∧
    checkedBase .request [comp "@method" [strParam "key" "a"] "POST"] [] = none ∧
    checkedBase .request [comp "date" [strParam "name" "a"] "x"] [] = none ∧
    checkedBase .response [comp "@status" [flag "req"] "200"] [] = none ∧
    checkedBase .request [comp "date" [strParam "sf" "x"] "x"] [] = none ∧
    checkedBase .request [comp "example-dict" [(octets "key", .token (octets "a"))] "1"] [] = none ∧
    checkedBase .request [comp "example-dict" [strParam "key" "A"] "1"] [] = none ∧
    checkedBase .request [comp "@query-param" [(octets "name", .integer 1)] "1"] [] = none ∧
    checkedBase .request [comp "example-dict" [flag "bs", flag "sf"] ":YT0x:"] [] = none ∧
    checkedBase .request [comp "example-dict" [flag "bs", strParam "key" "a"] ":YT0x:"] [] = none ∧
    checkedBase .request [comp "@query-param" [] "1"] [] = none := by
  decide +kernel

/-- The same components with only parameters that apply to them have a checked base, `sf` with
`key` included (§2.1 calls the pair redundant, not incompatible). -/
example : (checkedBase .request [comp "@method" [] "POST"] []).isSome ∧
    (checkedBase .request [comp "date" [flag "tr"] "x"] []).isSome ∧
    (checkedBase .request [comp "@query-param" [strParam "name" "a"] "1"] []).isSome ∧
    (checkedBase .request [comp "example-dict" [flag "sf"] "a=1"] []).isSome ∧
    (checkedBase .request [comp "example-dict" [strParam "key" "a", flag "sf"] "1"] []).isSome ∧
    (checkedBase .request [comp "example-dict" [flag "bs"] ":YT0x:"] []).isSome ∧
    (checkedBase .response [comp "@status" [] "200"] []).isSome := by
  decide +kernel

/-- §2.2, §2.2.9 and §2.4, the target message: `req` leaves no checked base in a request signature;
in a response signature, a derived component that targets requests needs `req`; `@status` is not
used in a request. -/
example : checkedBase .request [comp "date" [flag "req"] "x"] [] = none ∧
    (checkedBase .response [comp "date" [flag "req"] "x"] []).isSome ∧
    checkedBase .request [comp "@method" [flag "req"] "POST"] [] = none ∧
    (checkedBase .response [comp "@method" [flag "req"] "POST"] []).isSome ∧
    checkedBase .response [comp "@method" [] "POST"] [] = none ∧
    checkedBase .request [comp "@status" [] "200"] [] = none := by
  decide +kernel

/-- §2: identifiers are compared without regard to parameter order, so `"example-dict";sf;tr` and
`"example-dict";tr;sf` repeat an identifier, while `"example-dict";key="a"` and
`"example-dict";key="b"`, and `"content-digest"` and `"content-digest";req`, are distinct. -/
example : checkedBase .request
      [comp "example-dict" [flag "sf", flag "tr"] "a=1", comp "example-dict" [flag "tr", flag "sf"] "a=1"]
      [] = none ∧
    (checkedBase .request
      [comp "example-dict" [strParam "key" "a"] "1", comp "example-dict" [strParam "key" "b"] "2"]
      []).isSome ∧
    (checkedBase .response [field "content-digest" "x", fromReq (field "content-digest" "y")]
      []).isSome := by
  decide +kernel

/-- §2.1.1 (`sf`), §2.1.2 (`key`) and §2.1.3 (`bs`): the RFC's lines, in a checked base. -/
example : checkedBase .request [comp "example-dict" [flag "sf"] "a=1, b=2;x=1;y=2, c=(a b c)"] [] =
      some (octets ("\"example-dict\";sf: a=1, b=2;x=1;y=2, c=(a b c)\n" ++
        "\"@signature-params\": (\"example-dict\";sf)")) ∧
    checkedBase .request
      [comp "example-dict" [strParam "key" "a"] "1", comp "example-dict" [strParam "key" "d"] "?1",
       comp "example-dict" [strParam "key" "b"] "2;x=1;y=2",
       comp "example-dict" [strParam "key" "c"] "(a b c)"] [] =
      some (octets ("\"example-dict\";key=\"a\": 1\n\"example-dict\";key=\"d\": ?1\n" ++
        "\"example-dict\";key=\"b\": 2;x=1;y=2\n\"example-dict\";key=\"c\": (a b c)\n" ++
        "\"@signature-params\": (\"example-dict\";key=\"a\" \"example-dict\";key=\"d\" " ++
        "\"example-dict\";key=\"b\" \"example-dict\";key=\"c\")")) ∧
    checkedBase .request
      [comp "example-header" [flag "bs"] ":dmFsdWUsIHdpdGgsIGxvdHM=:, :b2YsIGNvbW1hcw==:"] [] =
      some (octets ("\"example-header\";bs: :dmFsdWUsIHdpdGgsIGxvdHM=:, :b2YsIGNvbW1hcw==:\n" ++
        "\"@signature-params\": (\"example-header\";bs)")) := by
  decide +kernel

/-- §2.1.4: a response signature with `@status` and the `tr` flag. -/
example : checkedBase .response
    [comp "@status" [] "200", field "trailer" "Expires",
     comp "expires" [flag "tr"] "Wed, 9 Nov 2022 07:28:00 GMT"] [] =
    some (octets ("\"@status\": 200\n\"trailer\": Expires\n" ++
      "\"expires\";tr: Wed, 9 Nov 2022 07:28:00 GMT\n" ++
      "\"@signature-params\": (\"@status\" \"trailer\" \"expires\";tr)")) := by
  decide +kernel

/-- §2.2.8: the `@query-param` lines of the RFC, with the empty value of `qux`; the encoded values
of the second request pass, and the unencoded ones the RFC calls invalid do not (an LF in a value, a
non-ASCII name). -/
example : checkedBase .request
      [comp "@query-param" [strParam "name" "baz"] "batman",
       comp "@query-param" [strParam "name" "qux"] "",
       comp "@query-param" [strParam "name" "param"] "value"] [] =
      some (octets ("\"@query-param\";name=\"baz\": batman\n\"@query-param\";name=\"qux\": \n" ++
        "\"@query-param\";name=\"param\": value\n" ++
        "\"@signature-params\": (\"@query-param\";name=\"baz\" \"@query-param\";name=\"qux\" " ++
        "\"@query-param\";name=\"param\")")) ∧
    (checkedBase .request
      [comp "@query-param" [strParam "name" "var"] "this%20is%20a%20big%0Amultiline%20value",
       comp "@query-param" [strParam "name" "bar"] "with%20plus%20whitespace",
       comp "@query-param" [strParam "name" "fa%C3%A7ade%22%3A%20"] "something"] []).isSome ∧
    checkedBase .request
      [comp "@query-param" [strParam "name" "var"] "this is a big\nmultiline value"] [] = none ∧
    checkedBase .request
      [⟨⟨.string (octets "@query-param"),
        [(octets "name", .string (octets "fa" ++ [0xc3, 0xa7] ++ octets "ade\": "))]⟩,
        octets "something"⟩] [] = none := by
  decide +kernel

/-- §2.4: a response signature covering the request's `@authority`, `@method`, `@path` and
`content-digest` with `req`, beside the response's own `content-digest`. -/
example : checkedBase .response
    [comp "@status" [] "503",
     field "content-digest"
       ("sha-512=:0Y6iCBzGg5rZtoXS95Ijz03mslf6KAMCloESHObf" ++
         "wnHJDbkkWWQz6PhhU9kxsTbARtY2PTBOzq24uJFpHsMuAg==:"),
     field "content-type" "application/json",
     fromReq (der "@authority"), fromReq (der "@method"), fromReq (der "@path"),
     fromReq (field "content-digest"
       ("sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A2svX+TaPm+" ++
         "AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:"))]
    [(octets "created", .integer 1618884479), (octets "keyid", .string (octets "test-key-ecc-p256"))] =
    some (octets ("\"@status\": 503\n" ++
     "\"content-digest\": sha-512=:0Y6iCBzGg5rZtoXS95Ijz03mslf6KAMCloESHObf" ++
     "wnHJDbkkWWQz6PhhU9kxsTbARtY2PTBOzq24uJFpHsMuAg==:\n" ++
     "\"content-type\": application/json\n" ++
     "\"@authority\";req: example.com\n\"@method\";req: POST\n\"@path\";req: /foo\n" ++
     "\"content-digest\";req: sha-512=:WZDPaVn/7XgHaAy8pmojAkGWoRx2UFChF41A" ++
     "2svX+TaPm+AbwAgBWnrIiYllu7BNNyealdVLvRwEmTHWXvJwew==:\n" ++
     "\"@signature-params\": (\"@status\" \"content-digest\" \"content-type\" " ++
     "\"@authority\";req \"@method\";req \"@path\";req \"content-digest\";req)" ++
     ";created=1618884479;keyid=\"test-key-ecc-p256\"")) := by
  decide +kernel

/-- §2.1 and §2.2 component names: lowercase field names and `@` names. -/
example : nameOk (octets "date") = true ∧ nameOk (octets "@method") = true ∧
    nameOk (octets "content-type") = true ∧ nameOk (octets "Date") = false ∧
    nameOk (octets "a b") = false ∧ nameOk (octets "@") = false ∧ nameOk [] = false := by
  decide +kernel

/-- §2.3 parameter types: Integers for `created` and `expires`, Strings for `alg`, `keyid`,
`nonce` and `tag`; keys do not repeat; other parameters are not constrained. -/
example : sigParamsOk params23 = true ∧
    sigParamsOk [(octets "expires", .string (octets "1"))] = false ∧
    sigParamsOk [(octets "alg", .token (octets "ed25519"))] = false ∧
    sigParamsOk [(octets "created", .integer 1), (octets "created", .integer 2)] = false ∧
    sigParamsOk [(octets "x-ext", .boolean true)] = true := by
  decide +kernel

/-! ## RFC 9530 -/

/-- SHA-256 of `helloContent`. -/
def helloSha256 : Bytes :=
  [95, 143, 4, 246, 163, 168, 146, 170, 171, 189, 219, 108, 242, 115, 137, 68, 147, 119, 57, 96,
   212, 163, 37, 177, 5, 254, 228, 110, 239, 67, 4, 241]

/-- SHA-256 of the empty content. -/
def emptySha256 : Bytes :=
  [227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36, 39, 174, 65, 228,
   100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85]

/-- The content of the RFC 9530 examples. -/
def helloContent : Bytes := octets "{\"hello\": \"world\"}"

/-- SHA-256 on the two contents the RFC 9530 examples hash. -/
def sha9530 (m : Bytes) : Bytes :=
  if m = helloContent then helloSha256 else if m = [] then emptySha256 else []

/-- Appendix D (`{"hello": "world"}`) and Appendix B.2 (empty content). -/
example : contentDigest sha9530 helloContent =
    some (octets "sha-256=:X48E9qOokqqrvdts8nOJRJN3OWDUoyWxBf7kbu9DBPE=:") := by
  decide +kernel
example : contentDigest sha9530 [] = some (octets "sha-256=:47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=:") := by
  decide +kernel

end Rfc9421Test
