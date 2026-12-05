/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9111HttpCache.Text

/-!
# RFC 9111 specification layer

An executable reading of the RFC 9111 clauses this package covers, written from the RFC text
alone: RFC 9111 as published at `https://www.rfc-editor.org/rfc/rfc9111.txt` (84,477 bytes,
SHA-256 `aeb52adb3279d5f23dae34f68af11bd5cef0a0aff7ffcd014c9ca93c5302cf3e`). The text is not
committed; `source/README.md` records the retrieval, a command that reproduces the hash, and the
errata checked. Section numbers refer to RFC 9111 unless prefixed with "RFC 9110".

* §5.2: `Cache-Control = #cache-directive`, `cache-directive = token [ "=" ( token /
  quoted-string ) ]`, with list syntax and quoted-string from RFC 9110 §5.6.1 and §5.6.4.
* §1.2.2: delta-seconds and the overflow rule.
* §4.2.1: freshness lifetime of a shared cache, with the duplicate-directive and invalid-value
  rules.
* §3, §3.3, §3.5 and §5.2.1.5: when a shared cache may store, the prerequisites for storing an
  incomplete or partial-content response, the Authorization rule, and the request `no-store`.
* §4.1: Vary matching.
-/

set_option autoImplicit false

namespace Rfc9111Cache.Spec

open Rfc9111Cache

/-! ## RFC 9110 §5.6.1 lists and §5.6.4 quoted strings -/

/-- Split a field value at commas outside quoted-strings, keeping the raw pieces. -/
def splitListGo (inQ esc : Bool) (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | c :: cs =>
    if inQ then
      if esc then splitListGo true false (c :: cur) cs
      else if c = '\\' then splitListGo true true (c :: cur) cs
      else if c = '"' then splitListGo false false (c :: cur) cs
      else splitListGo true false (c :: cur) cs
    else if c = ',' then cur.reverse :: splitListGo false false [] cs
    else if c = '"' then splitListGo true false (c :: cur) cs
    else splitListGo false false (c :: cur) cs

/-- RFC 9110 §5.6.1: list elements, `OWS` trimmed; empty elements are ignored. -/
def listElements (v : List Char) : List (List Char) :=
  ((splitListGo false false [] v).map trimOWS).filter (fun e => !e.isEmpty)

/-- RFC 9110 §5.6.4 `obs-text = %x80-FF`. -/
def isObsText (c : Char) : Bool := decide (0x80 ≤ c.toNat) && decide (c.toNat ≤ 0xFF)

/-- RFC 9110 §5.6.4 `qdtext = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text`. -/
def isQdtext (c : Char) : Bool :=
  c == '\t' || c == ' ' || c.toNat == 0x21 ||
    (decide (0x23 ≤ c.toNat) && decide (c.toNat ≤ 0x5B)) ||
    (decide (0x5D ≤ c.toNat) && decide (c.toNat ≤ 0x7E)) || isObsText c

/-- RFC 9110 §5.6.4: the character after `\` in `quoted-pair = "\" ( HTAB / SP / VCHAR /
obs-text )`. -/
def isQuotedPairChar (c : Char) : Bool :=
  c == '\t' || c == ' ' || (decide (0x21 ≤ c.toNat) && decide (c.toNat ≤ 0x7E)) || isObsText c

/-- Body of a quoted-string after the opening `DQUOTE`, with quoted-pairs resolved; `none`
unless every character is `qdtext` or a valid `quoted-pair` and the string ends at the closing
`DQUOTE`. -/
def unquoteBody : List Char → Option (List Char)
  | [] => none
  | ['"'] => some []
  | '"' :: _ :: _ => none
  | ['\\'] => none
  | '\\' :: c :: rest => if isQuotedPairChar c then (unquoteBody rest).map (c :: ·) else none
  | c :: rest => if isQdtext c then (unquoteBody rest).map (c :: ·) else none

/-- RFC 9110 §5.6.4 `quoted-string`, returned without its quotes and escapes. -/
def unquote? : List Char → Option (List Char)
  | '"' :: rest => unquoteBody rest
  | _ => none

/-- Split at the first `=`. -/
def splitFirstEq : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs =>
    if c = '=' then ([], some cs)
    else
      let r := splitFirstEq cs
      (c :: r.1, r.2)

/-! ## §5.2 cache directives -/

/-- A cache directive: lowercased name and optional argument. -/
structure Directive where
  /-- The directive name, lowercased. -/
  name : List Char
  /-- The argument, unquoted, if any. -/
  arg : Option (List Char)
  deriving DecidableEq, Repr

/-- `cache-directive = token [ "=" ( token / quoted-string ) ]`; `none` for an invalid element.
No whitespace is allowed around `=`. -/
def parseDirective (e : List Char) : Option Directive :=
  match splitFirstEq e with
  | (n, none) => if isToken n then some ⟨n.map lowerAscii, none⟩ else none
  | (n, some v) =>
    if !isToken n then none
    else if isToken v then some ⟨n.map lowerAscii, some v⟩
    else (unquote? v).map fun u => ⟨n.map lowerAscii, some u⟩

/-- The directives of a combined `Cache-Control` value, in order; invalid elements dropped. -/
def directives (v : List Char) : List Directive := (listElements v).filterMap parseDirective

/-- Whether a directive with this (lowercase) name is present. -/
def hasDirective (ds : List Directive) (n : List Char) : Bool :=
  ds.any fun d => decide (d.name = n)

/-- Arguments of every occurrence of a directive, in order (`none` for a bare occurrence). -/
def directiveArgs (ds : List Directive) (n : List Char) : List (Option (List Char)) :=
  (ds.filter fun d => decide (d.name = n)).map (·.arg)

/-! ## §1.2.2 delta-seconds -/

/-- `delta-seconds = 1*DIGIT`, as a mathematical integer. -/
def deltaSeconds? (a : List Char) : Option Nat := if isDigits a then some (decimal a) else none

/-- §1.2.2's overflow rule for a received delta-seconds value `n`, for a cache whose arithmetic type
represents the integers up to `maxRep`; `impl` is the value the cache considers. §1.2.2 says:

> If a cache receives a delta-seconds value greater than the greatest integer it can represent, or
> if any of its subsequent calculations overflows, the cache MUST consider the value to be
> 2147483648 (2^31) or the greatest positive integer it can conveniently represent.

with the note:

> The value 2147483648 is here for historical reasons, represents infinity (over 68 years), and
> does not need to be stored in binary form; an implementation could produce it as a string if any
> overflow occurs, even if the calculations are performed with an arithmetic type incapable of
> directly representing that number. What matters here is that an overflow be detected and not
> treated as a negative value in later calculations.

A representable value is kept exactly. Above `maxRep` the cache considers either 2^31, which by the
note conforms even when `maxRep < 2^31` (the value is then held outside the arithmetic type, such
as in a string), or `maxRep`, read as "the greatest positive integer it can conveniently
represent" and so only when `maxRep` is positive: with `maxRep = 0`, only 2^31 conforms. -/
def deltaConforms (maxRep n impl : Nat) : Prop :=
  if n ≤ maxRep then impl = n else impl = 2 ^ 31 ∨ (0 < maxRep ∧ impl = maxRep)

/-! ## §4.2.1 freshness lifetime (shared cache) -/

/-- §4.2.1 allows two readings of a duplicated directive: use the first, or treat the response
as stale. -/
inductive DupRule where
  | first
  | stale
  deriving DecidableEq, Repr

/-- Explicit lifetime from the directives: `none` when the directive is absent, `some none` for
"consider stale" (a duplicate under the stale reading, or an argument that is not
delta-seconds), `some (some n)` for a lifetime of `n` seconds. -/
def directiveLifetime (dup : DupRule) (ds : List Directive) (n : List Char) :
    Option (Option Nat) :=
  match directiveArgs ds n with
  | [] => none
  | a :: rest =>
    if dup = .stale && !rest.isEmpty then some none
    else some (a.bind deltaSeconds?)

/-- §4.2.1 for a shared cache: s-maxage, then max-age, then `Expires` minus `Date`
(`expiresLifetime`, computed by the caller, who passes 0 when `Expires` is not after `Date`; a
lifetime of 0 is never fresh, `isFresh_iff`), else no explicit lifetime. A present directive
decides even when its value is invalid (stale): an invalid `s-maxage` is not skipped in favor of
`max-age`. -/
def explicitLifetime (dup : DupRule) (ds : List Directive) (expiresLifetime : Option Nat) :
    Option (Option Nat) :=
  match directiveLifetime dup ds cs!"s-maxage" with
  | some l => some l
  | none =>
    match directiveLifetime dup ds cs!"max-age" with
    | some l => some l
    | none => expiresLifetime.map some

/-- §4.2: `response_is_fresh = (freshness_lifetime > current_age)`. -/
def isFresh (lifetime currentAge : Nat) : Bool := decide (currentAge < lifetime)

/-- §4.2.3 `current_age = corrected_initial_age + resident_time`, where
`corrected_initial_age = max(apparent_age, age_value + response_delay)`. -/
def currentAge (apparentAge ageValue responseDelay residentTime : Nat) : Nat :=
  max apparentAge (ageValue + responseDelay) + residentTime

/-! ## §3, §3.3, §3.5 and §5.2.1.5 storing (shared cache) -/

/-- Directive names used below: `no-store` (§5.2.2.5, and as a request directive §5.2.1.5). -/
def dNoStore : List Char := cs!"no-store"
/-- `no-cache` (§5.2.2.4). -/
def dNoCache : List Char := cs!"no-cache"
/-- `private` (§5.2.2.7). -/
def dPrivate : List Char := cs!"private"
/-- `public` (§5.2.2.9). -/
def dPublic : List Char := cs!"public"
/-- `max-age` (§5.2.2.1). -/
def dMaxAge : List Char := cs!"max-age"
/-- `s-maxage` (§5.2.2.10). -/
def dSMaxAge : List Char := cs!"s-maxage"
/-- `must-revalidate` (§5.2.2.2). -/
def dMustRevalidate : List Char :=
  cs!"must-revalidate"
/-- `must-understand` (§5.2.2.3). -/
def dMustUnderstand : List Char := cs!"must-understand"

/-- Status codes defined as heuristically cacheable: RFC 9110 §15.1's 200, 203, 204, 206, 300, 301,
308, 404, 405, 410, 414 and 501, and 451, which RFC 7725 §3 defines the same way: "A 451 response is
cacheable by default, i.e., unless otherwise indicated by the method definition or explicit cache
controls; see [RFC7234]." RFC 9110 §15.1 gives its list "in this specification" only, so other
specifications' definitions come in through
`StoreInput.heuristicallyCacheableElsewhere`; RFC 8470 §5.2, for instance, says "The 425 (Too Early)
status code is not cacheable by default." -/
def heuristicallyCacheable (status : Nat) : Bool :=
  [200, 203, 204, 206, 300, 301, 308, 404, 405, 410, 414, 501, 451].contains status

/-- The status codes whose definitions forbid storage, from RFC 6585, one sentence each:
"Responses with the 428 status code MUST NOT be stored by a cache." (§3),
"Responses with the 429 status code MUST NOT be stored by a cache." (§4),
"Responses with the 431 status code MUST NOT be stored by a cache." (§5), and
"Responses with the 511 status code MUST NOT be stored by a cache." (§6).
The 429 sentence closes §4, "429 Too Many Requests"
(https://www.rfc-editor.org/rfc/rfc6585#section-4), right after this paragraph:

> Note that this specification does not define how the origin server identifies the user, nor how
> it counts requests. For example, an origin server that is limiting request rates can do so based
> upon counts of requests on a per-resource basis, across the entire server, or even among a set of
> servers. Likewise, it might identify the user by its authentication credentials, or a stateful
> cookie.

> Responses with the 429 status code MUST NOT be stored by a cache.

RFC 6585 has no other storage rule, and RFC 9110 sets no such prohibition on its own status
codes. -/
def statusForbidsStorage (status : Nat) : Bool :=
  [428, 429, 431, 511].contains status

/-- A directive without an argument (the only form §5.2.2 defines for `public`,
`must-revalidate` and `must-understand`). -/
def hasBare (ds : List Directive) (n : List Char) : Bool :=
  ds.any fun d => decide (d.name = n) && d.arg.isNone

/-- A directive whose argument is delta-seconds (the form §5.2.2.1 and §5.2.2.10 define for
`max-age` and `s-maxage`). -/
def hasDelta (ds : List Directive) (n : List Char) : Bool :=
  ds.any fun d => decide (d.name = n) && (d.arg.bind deltaSeconds?).isSome

/-- §3.5: response directives that let a shared cache reuse a response to a request with
`Authorization`. A permission counts only in its defined form. -/
def allowsAuthorizedReuse (ds : List Directive) : Bool :=
  hasBare ds dMustRevalidate || hasBare ds dPublic || hasDelta ds dSMaxAge

/-- How much of a response the cache has received (§3.3; RFC 9110 §6.1 defines a complete
message). -/
inductive Received where
  /-- Not all of the response header section has been received. -/
  | partialHeader
  /-- The entire header section has been received, but the response is not complete. -/
  | incomplete
  /-- The response is complete (RFC 9110 §6.1): all octets its framing indicates are available. -/
  | complete
  deriving DecidableEq, Repr

/-- What §3 and §3.3 look at in a request/response pair. `methodUnderstood`, `statusUnderstood`,
`supportsRange`, `rangeUnitUnderstood`, `implementsRequestNoStore` and
`implementsMustUnderstand` are the cache's own capabilities (`statusUnderstood` is consulted only
by §3's conditional bullet and by §5.2.2.3: status 206 or 304, or `must-understand` present;
`methodIsGet`, `supportsRange` and `rangeUnitUnderstood` only by §3.3, for a response that is not
complete or has status 206); `methodAllowsCaching` and `statusAllowsCaching` are what the
definitions of the request method (RFC 9110 §9.2.3) and of the status code say about storing this
response; `received` is how much of the response has arrived; `cacheControl` and
`requestCacheControl` are the combined `Cache-Control` values of the response and the request
(`combinedValue` of their field lines). -/
structure StoreInput where
  /-- The cache understands the request method. -/
  methodUnderstood : Bool
  /-- The request method's definition allows caching this response: it explicitly allows caching,
  and every condition it sets for that holds for this response. RFC 9110 §9.2.3: "For a cache to
  store and use a response, the associated method needs to explicitly allow caching and to detail
  under what conditions a response can be used to satisfy subsequent requests; a method definition
  that does not do so cannot be cached." For the methods RFC 9110 defines, this is true for GET and
  HEAD ("The response to a GET request is cacheable", §9.3.1, and likewise for HEAD, §9.3.2); true
  for POST only when the response has explicit freshness information and a `Content-Location`
  equal to the request target (§9.3.3: "Responses to POST requests are only cacheable when they
  include explicit freshness information (see Section 4.2.1 of [CACHING]) and a Content-Location
  header field that has the same value as the POST's target URI (Section 8.7)."); and false for
  PUT, DELETE, CONNECT, OPTIONS and TRACE, whose responses "are not cacheable" (§9.3.4-§9.3.8). -/
  methodAllowsCaching : Bool
  /-- The request method is GET (§3.3 lets a cache store an incomplete response, or a 206 as if
  it were one, only for GET). -/
  methodIsGet : Bool
  /-- The response status code. -/
  status : Nat
  /-- The cache understands the response status code, in §3's sense: "In this context, a cache
  has "understood" a request method or a response status code if it recognizes it and implements
  all specified caching-related behavior." This is the condition §5.2.2.3 sets for ignoring
  `no-store`: the cache "understands and implements the status code's caching requirements".
  Other responses do not need it (Appendix B, on introducing `must-understand`: "caches are no
  longer required to understand the semantics of new response status codes unless it is present";
  RFC 9110 §15 has no counterpart of
  RFC 7231's "a recipient MUST NOT cache a response with an unrecognized status code"). -/
  statusUnderstood : Bool
  /-- External: no caching requirement in a specification other than RFC 6585 forbids storing a
  response with this status code. RFC 6585's prohibitions are derived from `status` itself
  (`statusForbidsStorage`) and do not depend on this input, which carries any defined elsewhere;
  the default asserts there are none. -/
  statusAllowsCaching : Bool := true
  /-- How much of the response has been received. -/
  received : Received
  /-- The cache supports the `Range` and `Content-Range` header fields (RFC 9110 §14.2, §14.4). -/
  supportsRange : Bool
  /-- The cache understands the range units used in those fields (RFC 9110 §14.1). -/
  rangeUnitUnderstood : Bool
  /-- The request carries `Authorization`. -/
  requestHasAuthorization : Bool
  /-- The request's combined `Cache-Control` field value. -/
  requestCacheControl : List Char
  /-- The cache implements the request `no-store` directive (§5.2.1.5). Request directives are
  advisory (§5.2.1: "caches MAY implement them, but are not required to"); the default is the
  cache that implements it. -/
  implementsRequestNoStore : Bool := true
  /-- The response's combined `Cache-Control` field value. -/
  cacheControl : List Char
  /-- The response has an `Expires` field. -/
  hasExpires : Bool
  /-- External: a specification other than RFC 9110 and RFC 7725 defines the response's status code
  as heuristically cacheable. The statuses those two define are derived from `status`
  (`heuristicallyCacheable`); the default asserts no other definition. -/
  heuristicallyCacheableElsewhere : Bool := false
  /-- The cache implements `must-understand` (§5.2.2.3). -/
  implementsMustUnderstand : Bool := false

/-- §5.2.2.7: a qualified `private` names a non-empty list of field names. -/
def validFieldList (a : List Char) : Bool :=
  let es := listElements a
  !es.isEmpty && es.all isToken

/-- §3.3, "Storing Incomplete Responses":

> If the request method is GET, the response status code is 200 (OK), and the entire response
> header section has been received, a cache MAY store a response that is not complete (Section
> 6.1 of [HTTP]) provided that the stored response is recorded as being incomplete. Likewise, a
> 206 (Partial Content) response MAY be stored as if it were an incomplete 200 (OK) response.
> However, a cache MUST NOT store incomplete or partial-content responses if it does not support
> the Range and Content-Range header fields or if it does not understand the range units used in
> those fields.

A complete response whose status is not 206 passes. A response that is not complete, or has
status 206, passes only when the request method is GET, the status is 200 or 206, the entire
header section has been received, and the cache supports `Range` and `Content-Range` and
understands the range units used in them. The first sentence is read as the only permission to
store a response that is not complete, so an incomplete response with another status, to another
method, or without its entire header section is not stored; "as if it were an incomplete 200 (OK)
response" puts a 206 under the same conditions. Recording the stored response as incomplete is
the cache's job, outside this decision. -/
def incompleteStorable (i : StoreInput) : Bool :=
  (decide (i.received = .complete) && i.status != 206) ||
    (i.methodIsGet && (i.status == 200 || i.status == 206) &&
      decide (i.received ≠ .partialHeader) && i.supportsRange && i.rangeUnitUnderstood)

/-- §3 for a shared cache, `mayStoreSharedWith honorMalformed`. RFC 9110 §15: valid status
codes are 100-599 and 1xx are interim, so a final status is 200-599; anything else is not a
valid status. The status must be understood when it is 206 or 304 or `must-understand` is
present, and storage needs a status code whose definition does not forbid it: RFC 6585's
prohibitions are checked from the status (`statusForbidsStorage`), and any defined elsewhere come
in through `statusAllowsCaching`. §5.2.2.3 says:

> The must-understand response directive limits caching of the response to a cache that
> understands and conforms to the requirements for that response's status code.

> A response that contains the must-understand directive SHOULD also contain the no-store
> directive. When a cache that implements the must-understand directive receives a response that
> includes it, the cache SHOULD ignore the no-store directive if it understands and implements the
> status code's caching requirements.

So with `must-understand` the status must be understood (`statusUnderstood`, which includes
implementing its caching requirements) and must allow storage (conformance: "Responses with the 428
status code MUST NOT be stored by a cache.", RFC 6585 §3). A response that
is not complete, or has status 206, must also meet §3.3 (`incompleteStorable`). A `private` forbids
storage unless every occurrence is qualified with a non-empty field-name list (`validFieldList`),
which permits a modified response (here: storage is permitted, and removing the named fields is
the cache's job); any other argument does not establish a modified response, so that `private` is
read as unqualified. Other directives count
only in their defined syntax (`hasBare`, `hasDelta`): bare `no-store`, `must-understand` and
`public`, delta-seconds `max-age` and `s-maxage`. With `honorMalformed`, a conservative
interpretation beyond the RFC, `no-store` (in the request or the response) and `must-understand`
also count in a malformed form. §3's status condition applies to every cache when
`must-understand` is present. A cache that implements `must-understand`
(`implementsMustUnderstand`) and understands the status ignores the response's `no-store`
(§5.2.2.3's SHOULD); one that does not honors it. A request `no-store` forbids storage at a cache
that implements it (`implementsRequestNoStore`; request directives are advisory, §5.2.1), whatever
the response says. §5.2.1.5: "The no-store request directive indicates that a cache MUST NOT store
any part of either this request or any response to it." No other cache extension is understood,
and no other request directive bears on storing. -/
def mayStoreSharedWith (honorMalformed : Bool) (i : StoreInput) : Bool :=
  let ds := directives i.cacheControl
  let restricts (n : List Char) : Bool := if honorMalformed then hasDirective ds n else hasBare ds n
  let privateForbids := ds.any fun d =>
    decide (d.name = dPrivate) && !((d.arg.map validFieldList).getD false)
  let rds := directives i.requestCacheControl
  let requestNoStore : Bool :=
    if honorMalformed then hasDirective rds dNoStore else hasBare rds dNoStore
  i.methodUnderstood && i.methodAllowsCaching && decide (200 ≤ i.status) && decide (i.status ≤ 599) &&
    ((i.status != 206 && i.status != 304 && !restricts dMustUnderstand) ||
      i.statusUnderstood) &&
    !statusForbidsStorage i.status && i.statusAllowsCaching &&
    incompleteStorable i &&
    !(restricts dNoStore &&
      !(i.implementsMustUnderstand && hasBare ds dMustUnderstand && i.statusUnderstood)) &&
    !(i.implementsRequestNoStore && requestNoStore) &&
    !privateForbids &&
    (!i.requestHasAuthorization || allowsAuthorizedReuse ds) &&
    (hasBare ds dPublic || i.hasExpires || hasDelta ds dMaxAge ||
      hasDelta ds dSMaxAge || heuristicallyCacheable i.status || i.heuristicallyCacheableElsewhere)

/-- §3 for a shared cache, reading directives only in their defined syntax. -/
def mayStoreShared (i : StoreInput) : Bool := mayStoreSharedWith false i

/-! ## §4.1 Vary -/

/-- The members of a `Vary` value: `#( "*" / field-name )`. -/
def varyMembers (v : List Char) : List (List Char) := listElements v

/-- §4.1: a stored response whose `Vary` contains `*` always fails to match. -/
def varyHasStar (v : List Char) : Bool := (varyMembers v).any fun m => decide (m = ['*'])

/-- A request's nominated field: `none` when absent (§4.1: an absent field matches only an
absent field), else its field-line values in order with surrounding `OWS` removed (RFC 9110
§5.5 excludes it from the value). The transformations §4.1 permits (combining field lines,
whitespace inside list syntax, field-specific normalization) are not applied: this is an
intended conservative approximation of §4.1 (equal line-by-line values are also equal after any
of those transformations), stated, not proved. -/
def nominated (h : Headers) (name : List Char) : Option (List (List Char)) :=
  if hasField h name then some ((fieldValues h name).map trimOWS) else none

/-- §4.1 match of two requests' nominated fields (`vary` is the stored response's combined
`Vary` value). -/
def varyMatch (vary : List Char) (r1 r2 : Headers) : Bool :=
  !varyHasStar vary &&
    (varyMembers vary).all fun n => decide (nominated r1 n = nominated r2 n)

/-! ## Properties -/

/-- §4.2: fresh exactly when the current age is below the freshness lifetime. -/
theorem isFresh_iff (lifetime age : Nat) : isFresh lifetime age = true ↔ age < lifetime := by
  unfold isFresh
  exact decide_eq_true_iff

/-- §4.2.3: the current age is at least the apparent age plus the resident time. -/
theorem currentAge_ge_apparent (apparentAge ageValue responseDelay residentTime : Nat) :
    apparentAge + residentTime ≤ currentAge apparentAge ageValue responseDelay residentTime :=
  Nat.add_le_add_right (Nat.le_max_left _ _) _

/-- §4.2.3: the current age is at least the corrected age value plus the resident time. -/
theorem currentAge_ge_corrected (apparentAge ageValue responseDelay residentTime : Nat) :
    ageValue + responseDelay + residentTime ≤
      currentAge apparentAge ageValue responseDelay residentTime :=
  Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- §4.1: `*` never matches. -/
theorem varyMatch_star (vary : List Char) (r1 r2 : Headers) (h : varyHasStar vary = true) :
    varyMatch vary r1 r2 = false := by
  unfold varyMatch
  rw [h]
  rfl

/-- §3.3: under either reading, a shared cache stores a response that is not complete, or has
status 206, only if the request method is GET, the status is 200 or 206, the entire header section
has been received, and the cache supports `Range` and `Content-Range` and understands the range
units used in them. -/
theorem mayStoreSharedWith_incomplete (honorMalformed : Bool) (i : StoreInput)
    (hStore : mayStoreSharedWith honorMalformed i = true)
    (hPartial : i.status = 206 ∨ i.received ≠ .complete) :
    i.methodIsGet = true ∧ (i.status = 200 ∨ i.status = 206) ∧ i.received ≠ .partialHeader ∧
      i.supportsRange = true ∧ i.rangeUnitUnderstood = true := by
  have h : incompleteStorable i = true := by
    cases hc : incompleteStorable i
    · simp [mayStoreSharedWith, hc] at hStore
    · rfl
  simp only [incompleteStorable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨hc, hs⟩ | ⟨⟨⟨⟨hg, hst⟩, hr⟩, hsr⟩, hu⟩
  · rcases hPartial with h206 | hnc
    · exact absurd h206 hs
    · exact absurd hc hnc
  · exact ⟨hg, hst, hr, hsr, hu⟩

/-- A directive present in its bare form is present. -/
theorem hasDirective_of_hasBare (ds : List Directive) (n : List Char) (h : hasBare ds n = true) :
    hasDirective ds n = true := by
  simp only [hasBare, hasDirective, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨d, hd, hn, _⟩ := h
  exact ⟨d, hd, hn⟩

/-- §5.2.1.5: under either reading, a cache that implements the request `no-store` directive does
not store a response to a request that carries it, whatever the response's directives. -/
theorem mayStoreSharedWith_requestNoStore (honorMalformed : Bool) (i : StoreInput)
    (hImpl : i.implementsRequestNoStore = true)
    (hNoStore : hasBare (directives i.requestCacheControl) dNoStore = true) :
    mayStoreSharedWith honorMalformed i = false := by
  cases honorMalformed <;>
    simp [mayStoreSharedWith, hImpl, hNoStore, hasDirective_of_hasBare _ _ hNoStore]

/-- RFC 6585 §3-§6: under either reading, a response with status 428, 429, 431 or 511 is never
stored, whatever the other inputs. -/
theorem mayStoreSharedWith_statusForbidsStorage (honorMalformed : Bool) (i : StoreInput)
    (h : statusForbidsStorage i.status = true) : mayStoreSharedWith honorMalformed i = false := by
  simp [mayStoreSharedWith, h]

/-- RFC 6585 §3-§6 for `mayStoreShared`: a response with status 428, 429, 431 or 511 is never
stored, whatever the other inputs. -/
theorem mayStoreShared_rfc6585 (i : StoreInput)
    (h : i.status = 428 ∨ i.status = 429 ∨ i.status = 431 ∨ i.status = 511) :
    mayStoreShared i = false :=
  mayStoreSharedWith_statusForbidsStorage false i (by
    rcases h with h | h | h | h <;> (rw [h]; decide))

/-- Under either reading, nothing is stored that the external `statusAllowsCaching` input
excludes. -/
theorem mayStoreSharedWith_statusAllowsCaching (honorMalformed : Bool) (i : StoreInput)
    (hStore : mayStoreSharedWith honorMalformed i = true) : i.statusAllowsCaching = true := by
  cases hs : i.statusAllowsCaching
  · simp [mayStoreSharedWith, hs] at hStore
  · rfl

/-- §5.2.2.3, "The must-understand response directive limits caching of the response to a cache
that understands and conforms to the requirements for that response's status code": under either
reading, a response with `must-understand` is stored only by a cache that understands its status
code (recognizes it and implements its caching requirements) and only when that status code's
definition does not forbid storing it. -/
theorem mayStoreSharedWith_mustUnderstand (honorMalformed : Bool) (i : StoreInput)
    (hStore : mayStoreSharedWith honorMalformed i = true)
    (hMU : hasBare (directives i.cacheControl) dMustUnderstand = true) :
    i.statusUnderstood = true ∧ statusForbidsStorage i.status = false ∧
      i.statusAllowsCaching = true := by
  refine ⟨?_, ?_, mayStoreSharedWith_statusAllowsCaching honorMalformed i hStore⟩
  · cases hsu : i.statusUnderstood
    · cases honorMalformed <;>
        simp [mayStoreSharedWith, hsu, hMU, hasDirective_of_hasBare _ _ hMU] at hStore
    · rfl
  · cases hf : statusForbidsStorage i.status
    · rfl
    · rw [mayStoreSharedWith_statusForbidsStorage honorMalformed i hf] at hStore
      exact absurd hStore Bool.false_ne_true

end Rfc9111Cache.Spec
