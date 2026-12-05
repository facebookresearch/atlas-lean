/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Serialize
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Bytes

/-!
# HTTP Message Signatures: the signature base (RFC 9421 §2) and Content-Digest (RFC 9530 §2)

Component identifiers, the `@signature-params` value and `Content-Digest` are RFC 8941
serializations, so they are the `StructuredFields` serializers with the RFC 8941 profile, over
octets; a value they cannot serialize (an Integer out of range, a String with a control character,
a malformed key or Token) gives `none`. The signature base is built from one list of covered
components: each line's identifier and the `@signature-params` Inner List come from the same
identifiers, in the same order (`signatureBase_eq_some`, `sigParams_ids`). `checkedBase` is the
§2.5 algorithm with its errors, for a signature that targets a request or a response (`Target`): it
adds the checks on the components (`baseOk`: distinct identifiers, component names, parameters and
values), on the signature parameters (`sigParamsOk`) and on the result (`asciiOk`)
(`checkedBase_eq_some`). Hashes and signatures are opaque.
-/

namespace Rfc9421.HttpSig

open StructuredFields StructuredFields.Spec
-- Octet comparisons use the `StructuredFields` `BEq UInt8` (by `DecidableEq`), not Core's, which
-- depends on `Classical.choice`.
open scoped StructuredFields

/-- A covered component (§2): its identifier, an Item whose bare item is the component name as a
String with the component's parameters (§2.1, §2.2), and the value derived for it. -/
structure Component where
  /-- The component identifier. -/
  id : Item
  /-- The component value. -/
  value : Bytes
  deriving DecidableEq, Repr

/-- The component named `name`, without parameters, with value `value`. -/
def Component.plain (name value : Bytes) : Component := ⟨⟨.string name, []⟩, value⟩

/-- The name an identifier carries, when its bare item is a String. -/
def Component.name (c : Component) : Option Bytes :=
  match c.id.bare with
  | .string s => some s
  | _ => none

/-- §2.5 step 2: `identifier ": " value LF` for one component; `none` when the identifier does
not serialize. -/
def line (c : Component) : Option Bytes :=
  (serItem .rfc8941 c.id).map fun idb => idb ++ [0x3a, 0x20] ++ c.value ++ [0x0a]

/-- §2.3: the `@signature-params` value, the covered identifiers in order as an Inner List with the
signature parameters. -/
def sigParams (cs : List Component) (ps : Params) : Option Bytes :=
  serInnerList .rfc8941 (cs.map (·.id)) ps

/-- `"@signature-params": `, the start of the last line (§2.5 step 3). -/
def sigParamsPrefix : Bytes := octets "\"@signature-params\": "

/-- §2.5 steps 2–3: a line per covered component, in order, then the `@signature-params` line, whose
value is `sigParams` of the same components, with no final newline. -/
def signatureBase (cs : List Component) (ps : Params) : Option Bytes := do
  let ls ← cs.mapM line
  let sp ← sigParams cs ps
  pure (ls.flatten ++ sigParamsPrefix ++ sp)

/-- A signature base is the lines of the covered components, in order, followed by the
`@signature-params` line of the same components. -/
theorem signatureBase_eq_some {cs : List Component} {ps : Params} {b : Bytes} :
    signatureBase cs ps = some b ↔
      ∃ ls sp, cs.mapM line = some ls ∧ sigParams cs ps = some sp ∧
        b = ls.flatten ++ sigParamsPrefix ++ sp := by
  unfold signatureBase
  cases h1 : cs.mapM line <;> cases h2 : sigParams cs ps <;> simp [eq_comm]

/-- The `@signature-params` value lists exactly the identifiers of the covered components, in
order. -/
theorem sigParams_ids (cs : List Component) (ps : Params) :
    sigParams cs ps = serInnerList .rfc8941 (cs.map (·.id)) ps := rfl

/-- Each line starts with its component's serialized identifier and ends with its value. -/
theorem line_eq_some {c : Component} {l : Bytes} :
    line c = some l ↔
      ∃ idb, serItem .rfc8941 c.id = some idb ∧ l = idb ++ [0x3a, 0x20] ++ c.value ++ [0x0a] := by
  unfold line
  cases h : serItem .rfc8941 c.id <;> simp [eq_comm]

/-- A component name (§2.1, §2.2): an HTTP field's is its field name (an RFC 9110 §5.1 token) in
lowercase, and a derived component's is `@` followed by a lowercase name. -/
def nameOk (n : Bytes) : Bool :=
  let ok (s : Bytes) : Bool := !s.isEmpty && s.all fun c => isTchar c && !isUcAlpha c
  match n with
  | c :: rest => if c = 0x40 then ok rest else ok n
  | [] => false

/-- The message a signature targets, or the message a component value is taken from (§2.2,
§2.4). -/
inductive Target where
  /-- An HTTP request. -/
  | request
  /-- An HTTP response. -/
  | response
  deriving DecidableEq, Repr

/-- RFC 9421 §6.4.2 (Table 4), the derived component names and the message each targets:
`@method`, `@target-uri`, `@authority`, `@scheme`, `@request-target`, `@path`, `@query` and
`@query-param` target a request, `@status` a response. `@signature-params`, also in the table, is
not a covered component (§2.3: "the component identifier MUST NOT be enumerated within the set of
covered components for any signature, including itself"), and a name the table does not list is
unknown (§2.5 step 2.5: "If the derived component name is unknown or the value cannot be derived,
produce an error."); both give `none`. -/
def derivedTarget (n : Bytes) : Option Target :=
  if n = octets "@method" ∨ n = octets "@target-uri" ∨ n = octets "@authority" ∨
      n = octets "@scheme" ∨ n = octets "@request-target" ∨ n = octets "@path" ∨
      n = octets "@query" ∨ n = octets "@query-param" then some .request
  else if n = octets "@status" then some .response
  else none

/-- A Boolean parameter value (§2.1, §2.4: "A Boolean flag"). -/
def isBoolean : BareItem → Bool
  | .boolean _ => true
  | _ => false

/-- A String parameter value. -/
def isString : BareItem → Bool
  | .string _ => true
  | _ => false

/-- RFC 9421 §2.1, the parameters of an HTTP field component and their types:

> Any HTTP field component identifiers MAY have the following parameters in specific
> circumstances, each described in detail in their own sections:
>
> sf  A Boolean flag indicating that the component value is serialized using strict encoding of
> the Structured Field value (Section 2.1.1).
>
> key  A String parameter used to select a single member value from a Dictionary Structured Field
> (Section 2.1.2).
>
> bs  A Boolean flag indicating that individual field values are encoded using Byte Sequence data
> structures before being combined into the component value (Section 2.1.3).
>
> req  A Boolean flag for signed responses indicating that the component value is derived from the
> request that triggered this response message and not from the response message directly.  Note
> that this parameter can also be applied to any derived component identifiers that target the
> request (Section 2.4).
>
> tr  A Boolean flag indicating that the field value is taken from the trailers of the message as
> defined in Section 6.5 of [HTTP].  If this flag is absent, the field value is taken from the
> header fields of the message as defined in Section 6.3 of [HTTP] (Section 2.1.4).

The `key` String is a Dictionary member key (§2.1.2: "an individual member in the value of that
Dictionary is identified by using the parameter key and the Dictionary member key as a String
value"), so it has the RFC 8941 key syntax (`serKey`). -/
def fieldParamOk (k : Key) (v : BareItem) : Bool :=
  if k = octets "sf" ∨ k = octets "bs" ∨ k = octets "req" ∨ k = octets "tr" then isBoolean v
  else if k = octets "key" then
    match v with
    | .string s => (serKey s).isSome
    | _ => false
  else false

/-- The parameters of the derived component named `n` and their types: `req`, a Boolean, on a
component that targets a request (§2.4: "This parameter can be applied to both HTTP fields and
derived components that target the request, with the same semantics."), and `name`, a String, on
`@query-param` (§2.2.8: "The REQUIRED name parameter of each component identifier contains the
encoded nameString of a single query parameter as a String value."). -/
def derivedParamOk (n : Bytes) (k : Key) (v : BareItem) : Bool :=
  if k = octets "req" then decide (derivedTarget n = some .request) && isBoolean v
  else if k = octets "name" then decide (n = octets "@query-param") && isString v
  else false

/-- The parameters `ps` have the key `k`. -/
def hasParam (ps : Params) (k : String) : Bool := ps.any fun p => decide (p.1 = octets k)

/-- RFC 9421 §2.5 step 2.5 on the parameters `ps` of a component identifier named `n`, in a
signature that targets `t`:

> *  If the component identifier has a parameter that is not understood, produce an error.
>
> *  If the component identifier has parameters that are mutually incompatible with one another,
>    such as bs and sf, produce an error.
>
> *  If the component identifier contains the req parameter and the target message is a request,
>    produce an error.
>
> *  If the component identifier contains the req parameter and the target message is a response,
>    the context for the component value is the related request message of the target response
>    message.  Otherwise, the context for the component value is the target message.
>
> *  If the component name starts with an "at" (@) character, derive the component's value from
>    the message according to the specific rules defined for the derived component, as provided in
>    Section 2.2, including processing of any known valid parameters.  If the derived component
>    name is unknown or the value cannot be derived, produce an error.

and the error §2.5 lists after the algorithm, "The component identifier includes a parameter that
is unknown or does not apply to the component identifier to which it is attached." The understood
parameters are those of the §6.5.2 registry, `fieldParamOk` for an HTTP field and `derivedParamOk`
for a derived component. Their keys are unique (RFC 8941 §3.1.2: "The keys are unique within the
scope of the Parameters they occur within"). `bs` is incompatible with `sf` and `key` (§2.1: "The
bs parameter, which requires the raw bytes of the field values from the message, is not compatible
with the use of the sf or key parameters"). The context must be a message the derived component
targets (`derivedTarget`): §2.2 "If the target message of the signature is a response, derived
components that target request messages can be included by using the req parameter", and §2.2.9
"The @status component identifier MUST NOT be used in a request message." `@query-param` has its
REQUIRED `name` (§2.2.8). -/
def paramsOk (t : Target) (n : Bytes) (ps : Params) : Bool :=
  decide (KeysUnique ps) && !(hasParam ps "req" && decide (t = .request)) &&
    (if n.head? = some 0x40 then
      ps.all (fun p => derivedParamOk n p.1 p.2) &&
        decide (derivedTarget n = some (if hasParam ps "req" then .request else t)) &&
        (!decide (n = octets "@query-param") || hasParam ps "name")
    else
      ps.all (fun p => fieldParamOk p.1 p.2) &&
        !(hasParam ps "bs" && (hasParam ps "sf" || hasParam ps "key")))

/-- RFC 9421 §2.2: "Derived component values MUST be limited to printable characters and spaces and
MUST NOT contain any newline characters.  Derived component values MUST NOT start or end with
whitespace characters." In the §2.5 ABNF, `derived-component-value = *( VCHAR / SP )`. -/
def derivedCharsOk (v : Bytes) : Bool :=
  v.all (fun c => 0x20 ≤ c && c ≤ 0x7e) && v.head? != some 0x20 && v.getLast? != some 0x20

/-- An HTTP field value (RFC 9110 §5.5), the `*field-content` of a signature base line (RFC 9421
§2.5):

>     field-value    = *field-content
>     field-content  = field-vchar
>                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
>     field-vchar    = VCHAR / obs-text
>     obs-text       = %x80-FF

so no CR, LF, NUL or other control character except an inner HTAB, and "A field value does not
include leading or trailing whitespace." The signature base line also excludes `obs-text` ("no
obs-fold nor obs-text"), which step 4 rejects as non-ASCII (`asciiOk`). -/
def fieldValueOk (v : Bytes) : Bool :=
  let vchar (c : UInt8) : Bool := (0x21 ≤ c && c ≤ 0x7e) || 0x80 ≤ c
  v.all (fun c => vchar c || decide (c = 0x20) || decide (c = 0x09)) && v.head?.all vchar &&
    v.getLast?.all vchar

/-- RFC 9421 §2.5 step 2.5 for one covered component of a signature that targets `t`: the identifier
is a String with a component name (`nameOk`) and parameters that pass `paramsOk`, and the value is a
derived component value (`derivedCharsOk`) when the name starts with `@` and a field value
(`fieldValueOk`) otherwise. Neither has a CR or LF, so a value cannot add a line to the base. -/
def componentOk (t : Target) (c : Component) : Bool :=
  match c.name with
  | some n => nameOk n && paramsOk t n c.id.params &&
      (if n.head? = some 0x40 then derivedCharsOk c.value else fieldValueOk c.value)
  | none => false

/-- RFC 9421 §2: two component identifiers are the same when they have the same name and the same
parameters, in any order: "One component identifier is distinct from another if the component name
differs or if any of the parameters differ for the same component name." and "the order of
parameters is not significant when comparing two component identifiers for equality checks.  That
is to say, "foo";bar;baz cannot be in the same message as "foo";baz;bar, since these two component
identifiers are equivalent". Two parameter lists with unique keys (`paramsOk`) are the same up to
order when they have the same length and each entry of one is an entry of the other. -/
def sameId (a b : Item) : Bool :=
  decide (a.bare = b.bare) && decide (a.params.length = b.params.length) &&
    a.params.all fun p => b.params.any fun q => decide (q = p)

/-- RFC 9421 §2: "Within a single list of covered components, each component identifier MUST occur
only once." (§2.5 step 2.1: "If the component identifier (including its parameters) has already
been added to the signature base, produce an error.") -/
def idsDistinct : List Item → Bool
  | [] => true
  | i :: rest => rest.all (fun j => !sameId i j) && idsDistinct rest

/-- §2.5 error conditions on the covered components of a signature that targets `t`: an identifier
repeats, up to the order of its parameters (step 2.1, `idsDistinct`), or a component fails step 2.5
(`componentOk`): its identifier is not a String naming a component, has a parameter that is
unknown, does not apply, has the wrong type, repeats or is incompatible with another, or names a
derived component that is unknown, is `@signature-params` (§2.3) or cannot be derived in the
context; or its value is not a derived component value or a field value. Step 4's non-ASCII
condition is `asciiOk`. -/
def baseOk (t : Target) (cs : List Component) : Bool :=
  idsDistinct (cs.map (·.id)) && cs.all (componentOk t)

/-- §2.3: the signature parameters are an ordered map whose defined parameters have their types:
`created` and `expires` are Integers, and `nonce`, `alg`, `keyid` and `tag` are Strings. Other
(registered) parameters are not constrained here. -/
def sigParamsOk (ps : Params) : Bool :=
  decide (ps.map (·.1)).Nodup &&
    ps.all fun p =>
      if p.1 = octets "created" ∨ p.1 = octets "expires" then
        (match p.2 with | .integer _ => true | _ => false)
      else if p.1 = octets "nonce" ∨ p.1 = octets "alg" ∨ p.1 = octets "keyid" ∨ p.1 = octets "tag" then
        (match p.2 with | .string _ => true | _ => false)
      else true

/-- RFC 9421 §2.5 step 4: a signature base with a non-ASCII octet is an error. -/
def asciiOk (s : Bytes) : Bool := s.all fun c => c < 0x80

/-- RFC 9421 §2.5 with its errors: the signature base of the covered components and signature
parameters of a signature that targets `t`, or `none` when a component or parameter check fails
(`baseOk`, `sigParamsOk`), when serialization fails, or when the base is not ASCII (step 4). -/
def checkedBase (t : Target) (cs : List Component) (ps : Params) : Option Bytes :=
  if baseOk t cs && sigParamsOk ps then (signatureBase cs ps).filter asciiOk else none

/-- A checked base is a signature base that passed every check. -/
theorem checkedBase_eq_some {t : Target} {cs : List Component} {ps : Params} {b : Bytes} :
    checkedBase t cs ps = some b ↔
      baseOk t cs = true ∧ sigParamsOk ps = true ∧ signatureBase cs ps = some b ∧
        asciiOk b = true := by
  unfold checkedBase
  cases h1 : baseOk t cs <;> cases h2 : sigParamsOk ps <;> simp [Option.filter_eq_some_iff]

/-- The request context of the derived components RFC 9421 §2.2.1, §2.2.3, §2.2.4 and §2.2.6
define. `authority` is `host[:port]` as received; `path` excludes the query. -/
structure Request where
  /-- The request method (`@method`). -/
  method : Bytes
  /-- The target URI scheme (`@scheme`). -/
  scheme : Bytes
  /-- The authority as received (`@authority`). -/
  authority : Bytes
  /-- The path, without the query (`@path`). -/
  path : Bytes
  deriving DecidableEq, Repr

/-- The default port of `http` and `https` (RFC 9110 §4.2.1–4.2.2). -/
def defaultPort (scheme : Bytes) : Option Bytes :=
  if scheme = octets "http" then some (octets "80")
  else if scheme = octets "https" then some (octets "443")
  else none

/-- `s` without the suffix `suf` when it ends with it, else `s`. -/
def stripSuffix (s suf : Bytes) : Bytes :=
  if suf.isSuffixOf s then s.take (s.length - suf.length) else s

/-- RFC 9421 §2.2.3 normalization by RFC 9110 §4.2.3: the host is lowercased and a default port is
omitted; an empty port is the default (RFC 9110 §4.2.3 example `EXAMPLE.com:/`, RFC 3986 §6.2.3).
RFC 9110 §4.2.3 also decodes percent-encoded unreserved characters, and a port written with
leading zeros (`:0443`) equals the default numerically; neither step is included, so this is the
normal form only of authorities without `%` whose port is `portCanonical`. -/
def normAuthority (scheme authority : Bytes) : Bytes :=
  let a := Rfc3986Uri.lowerAscii authority
  let a' := match defaultPort (Rfc3986Uri.lowerAscii scheme) with
    | some p => stripSuffix a (0x3a :: p)
    | none => a
  if a'.getLast? = some 0x3a then a'.dropLast else a'

/-- The port, the octets after the last `:`, has no leading zero, and the authority is not a
bracketed IPv6 literal (whose last `:` may be inside the brackets); those are outside the domain of
`normAuthority`. -/
def portCanonical (authority : Bytes) : Bool :=
  if authority.head? = some 0x5b then false
  else
    match (authority.reverse.takeWhile (· ≠ 0x3a)).reverse with
    | c :: _ :: _ => if c = 0x30 then !authority.contains 0x3a else true
    | _ => true

/-- RFC 9421 §2.2: the value of `@method` (no case change, §2.2.1), `@authority` (§2.2.3),
`@scheme` (lowercase, §2.2.4) and `@path` (empty path is `/`, §2.2.6). -/
def derivedValue (r : Request) (name : Bytes) : Option Bytes :=
  if name = octets "@method" then some r.method
  else if name = octets "@authority" then some (normAuthority r.scheme r.authority)
  else if name = octets "@scheme" then some (Rfc3986Uri.lowerAscii r.scheme)
  else if name = octets "@path" then some (if r.path = [] then [0x2f] else r.path)
  else none

/-- The derived component `name` of a request, without parameters (§2.2). -/
def derived (r : Request) (name : Bytes) : Option Component :=
  (derivedValue r name).map (Component.plain name)

/-- RFC 9530 §2: a `Content-Digest` Dictionary with one `sha-256` member, the Byte Sequence of the
SHA-256 digest of the message content. -/
def contentDigest (sha256 : Bytes → Bytes) (content : Bytes) : Option Bytes :=
  serDict .rfc8941 [(octets "sha-256", .item ⟨.byteSeq (sha256 content), []⟩)]

end Rfc9421.HttpSig
