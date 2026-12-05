/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9111HttpCache.Spec

/-!
# Specification examples and boundary cases

Every example is checked by the kernel, by `decide +kernel` or `decide` (`deltaConforms` is
unfolded first).
-/

set_option autoImplicit false

namespace Rfc9111Cache.Examples.Spec

open Rfc9111Cache Rfc9111Cache.Spec

/-! ## RFC 9110 §5.6.1 lists and §5.6.4 quoted strings -/

example : listElements cs!"no-cache, max-age=60" = [cs!"no-cache", cs!"max-age=60"] := by
  decide +kernel
-- Empty elements are ignored; a comma inside a quoted-string does not split.
example : listElements cs!", ,a,\t,b" = [cs!"a", cs!"b"] := by decide +kernel
example : listElements cs!"no-cache=\"a, b\", public" =
    [cs!"no-cache=\"a, b\"", cs!"public"] := by decide +kernel

/-! ## RFC 9110 §5.3 combining field lines -/

-- `Cache-Control` and `Vary` field lines combine in order, joined by comma SP; names compare
-- case-insensitively and other fields are skipped.
example : combinedValue [(cs!"Cache-Control", cs!"no-cache"), (cs!"Date", cs!"x"),
    (cs!"cache-control", cs!"max-age=60")] ⟨cs!"Cache-Control", by decide +kernel⟩ =
    cs!"no-cache, max-age=60" := by decide +kernel
example : directives (combinedValue [(cs!"Cache-Control", cs!"no-cache"),
    (cs!"cache-control", cs!"max-age=60")] ⟨cs!"cache-control", by decide +kernel⟩) =
    [⟨cs!"no-cache", none⟩, ⟨cs!"max-age", some cs!"60"⟩] := by decide +kernel
example : varyMembers (combinedValue [(cs!"Vary", cs!"Accept-Encoding"), (cs!"VARY", cs!"Cookie")]
    ⟨cs!"vary", by decide +kernel⟩) = [cs!"Accept-Encoding", cs!"Cookie"] := by decide +kernel
-- `Set-Cookie` does not use the list syntax (RFC 9110 §5.3's note), so it is not a
-- `ListFieldName` and its field lines cannot be combined (`isListField_not_setCookie`).
example : isListField cs!"Set-Cookie" = false := by decide +kernel
example : isListField cs!"SET-COOKIE" = false := by decide +kernel

/-! ## §5.2 directives -/

example : directives cs!"Max-Age=60" = [⟨cs!"max-age", some cs!"60"⟩] := by
  decide +kernel
-- §5.2: recipients ought to accept the quoted-string form of an argument.
example : directives cs!"max-age=\"60\"" = [⟨cs!"max-age", some cs!"60"⟩] := by
  decide +kernel
example : directives cs!"private=\"Set-Cookie\"" =
    [⟨cs!"private", some cs!"Set-Cookie"⟩] := by decide +kernel
-- No whitespace is allowed around "="; such an element is not a directive.
example : directives cs!"max-age = 60" = [] := by decide +kernel

-- Quoted strings: qdtext and quoted-pair character domains.
example : directives cs!"x=\"a\tb c\"" = [⟨cs!"x", some cs!"a\tb c"⟩] := by
  decide +kernel
example : directives cs!"x=\"a\\\"b\"" = [⟨cs!"x", some cs!"a\"b"⟩] := by
  decide +kernel
example : directives cs!"x=\"a\x01b\"" = [] := by decide +kernel
example : directives cs!"x=\"a\\\x01\"" = [] := by decide +kernel
example : directives cs!"x=\"a\x7fb\"" = [] := by decide +kernel
example : directives ['x', '=', '"', '\x80', '"'] = [⟨cs!"x", some ['\x80']⟩] := by
  decide +kernel

/-! ## §1.2.2 delta-seconds -/

example : deltaSeconds? cs!"0" = some 0 := by decide +kernel
example : deltaSeconds? cs!"2147483648" = some 2147483648 := by decide +kernel
example : deltaSeconds? cs!"+5" = none := by decide +kernel
example : deltaSeconds? cs!"1d" = none := by decide +kernel
example : deltaSeconds? cs!"" = none := by decide +kernel
-- An implementation that holds 63-bit values must keep 2^63 - 1 and saturate above it.
example : deltaConforms (2 ^ 63 - 1) (2 ^ 63 - 1) (2 ^ 63 - 1) := by unfold deltaConforms; decide
example : deltaConforms (2 ^ 63 - 1) (2 ^ 64) (2 ^ 31) := by unfold deltaConforms; decide
example : ¬ deltaConforms (2 ^ 63 - 1) (2 ^ 64) 0 := by unfold deltaConforms; decide
-- §1.2.2's note: 2^31 conforms even for an arithmetic type that cannot represent it (the value can
-- be produced as a string); so does the type's own maximum, and nothing else above it.
example : deltaConforms (2 ^ 31 - 1) (2 ^ 31) (2 ^ 31) := by unfold deltaConforms; decide
example : deltaConforms (2 ^ 31 - 1) (2 ^ 31) (2 ^ 31 - 1) := by unfold deltaConforms; decide
example : ¬ deltaConforms (2 ^ 31 - 1) (2 ^ 31) (2 ^ 31 + 1) := by unfold deltaConforms; decide
-- The fallback is the greatest *positive* representable integer: a cap of 0 leaves only 2^31.
example : ¬ deltaConforms 0 1 0 := by unfold deltaConforms; decide
example : deltaConforms 0 1 (2 ^ 31) := by unfold deltaConforms; decide
example : deltaConforms 0 0 0 := by unfold deltaConforms; decide

/-! ## §4.2.1 freshness lifetime -/

example : explicitLifetime .first (directives cs!"s-maxage=10, max-age=60") none =
    some (some 10) := by decide +kernel
example : explicitLifetime .first (directives cs!"max-age=60") (some 5) = some (some 60) := by
  decide +kernel
example : explicitLifetime .first (directives cs!"public") (some 5) = some (some 5) := by
  decide +kernel
example : explicitLifetime .first (directives cs!"public") none = none := by decide +kernel
-- Duplicates: the first, or stale.
example : explicitLifetime .first (directives cs!"max-age=100, max-age=5") none =
    some (some 100) := by decide +kernel
example : explicitLifetime .stale (directives cs!"max-age=100, max-age=5") none =
    some none := by decide +kernel
-- An argument that is not delta-seconds makes the response stale.
example : explicitLifetime .first (directives cs!"max-age=1d") none = some none := by
  decide +kernel
example : isFresh 60 59 = true := by decide
example : isFresh 60 60 = false := by decide
example : currentAge 3 10 2 100 = 112 := by decide

/-! ## §3 and §3.5 storing in a shared cache -/

/-- A complete response to a GET without request `Cache-Control`, whose method the cache
understands; `statusUnderstood` is false (it matters only for 206, 304 and `must-understand`), and
the cache does not support `Range` (it matters only for a response that is not complete or has
status 206). -/
def store (status : Nat) (auth : Bool) (cc : List Char) : StoreInput :=
  { methodUnderstood := true, methodAllowsCaching := true, methodIsGet := true, status := status,
    statusUnderstood := false, received := .complete, supportsRange := false,
    rangeUnitUnderstood := false, requestHasAuthorization := auth, requestCacheControl := cs!"",
    cacheControl := cc, hasExpires := false }

example : mayStoreShared (store 200 false cs!"") = true := by decide +kernel
example : mayStoreShared (store 200 false cs!"no-store") = false := by decide +kernel
example : mayStoreShared (store 200 false cs!"private") = false := by decide +kernel
-- A qualified private lets a shared cache store the response without the named fields.
example : mayStoreShared (store 200 false cs!"private=\"Set-Cookie\"") = true := by decide +kernel
-- §3.5: a request with Authorization needs public, s-maxage or must-revalidate.
example : mayStoreShared (store 200 true cs!"") = false := by decide +kernel
example : mayStoreShared (store 200 true cs!"max-age=60") = false := by decide +kernel
example : mayStoreShared (store 200 true cs!"public") = true := by decide +kernel
example : mayStoreShared (store 200 true cs!"s-maxage=60") = true := by decide +kernel
example : mayStoreShared (store 200 true cs!"must-revalidate") = true := by decide +kernel
-- 451 is heuristically cacheable (RFC 7725 §3); 425 is not (RFC 8470 §5.2). A status code defined as
-- heuristically cacheable elsewhere counts through `heuristicallyCacheableElsewhere`.
example : mayStoreShared (store 451 false cs!"") = true := by decide +kernel
example : mayStoreShared (store 425 false cs!"") = false := by decide +kernel
example : mayStoreShared (store 299 false cs!"") = false := by decide +kernel
example : mayStoreShared { store 299 false cs!"" with heuristicallyCacheableElsewhere := true } =
    true := by decide +kernel
-- 302 is not heuristically cacheable; it needs explicit freshness or public.
example : mayStoreShared (store 302 false cs!"") = false := by decide +kernel
example : mayStoreShared (store 302 false cs!"max-age=60") = true := by decide +kernel
example : mayStoreShared { store 302 false cs!"" with hasExpires := true } = true := by
  decide +kernel
example : mayStoreShared (store 206 false cs!"max-age=60") = false := by decide +kernel

-- The method must be understood; the status must be final (200-599).
example : mayStoreShared { store 200 false cs!"max-age=60" with methodUnderstood := false } =
    false := by decide +kernel
-- A method whose definition does not allow caching this response blocks storage even for a
-- heuristically cacheable status or an explicit freshness lifetime: CONNECT, PUT, DELETE, OPTIONS
-- and TRACE (RFC 9110 §9.3.4-§9.3.8), or a POST whose response lacks explicit freshness information
-- or a Content-Location equal to the target URI (§9.3.3).
example : mayStoreShared { store 200 false cs!"" with methodAllowsCaching := false } = false := by
  decide +kernel
example : mayStoreShared { store 200 false cs!"public, max-age=60" with methodAllowsCaching := false } =
    false := by decide +kernel
-- A 200 to a POST without explicit freshness information: POST's definition does not allow
-- caching it, so the heuristically cacheable status does not make it storable.
example : mayStoreShared { store 200 false cs!"" with
    methodIsGet := false, methodAllowsCaching := false } = false := by decide +kernel
example : mayStoreShared (store 599 false cs!"public") = true := by decide +kernel
example : mayStoreShared (store 600 false cs!"public") = false := by decide +kernel
example : mayStoreShared (store 199 false cs!"public") = false := by decide +kernel
-- must-understand requires an understood status.
example : mayStoreShared (store 200 false cs!"must-understand, max-age=60") = false := by
  decide +kernel
example : mayStoreShared { store 200 false cs!"must-understand, max-age=60" with
    statusUnderstood := true } = true := by decide +kernel
example : mayStoreShared { store 200 false cs!"must-understand, no-store" with
    statusUnderstood := true } = false := by decide +kernel
-- RFC 6585's four status codes are never stored, read from the status alone, even by a cache that
-- understands the status and implements must-understand ("Responses with the 428 status code MUST
-- NOT be stored by a cache.").
example : mayStoreShared (store 428 false cs!"public") = false := by decide +kernel
example : mayStoreShared { store 428 false cs!"must-understand, no-store, public" with
    statusUnderstood := true, implementsMustUnderstand := true } = false := by decide +kernel
-- The same directives on an understood cacheable status are stored.
example : mayStoreShared { store 200 false cs!"must-understand, no-store, public" with
    statusUnderstood := true, implementsMustUnderstand := true } = true := by decide +kernel
example : mayStoreShared (store 429 false cs!"public, max-age=60") = false := by decide +kernel
example : mayStoreShared (store 431 false cs!"public, max-age=60") = false := by decide +kernel
example : mayStoreShared (store 511 false cs!"public, max-age=60") = false := by decide +kernel
-- A status code the cache does not recognize may be stored without must-understand (Appendix B),
-- unless another specification forbids it (`statusAllowsCaching`).
example : mayStoreShared (store 299 false cs!"public") = true := by decide +kernel
example : mayStoreShared { store 299 false cs!"public" with statusAllowsCaching := false } =
    false := by decide +kernel
-- A storage permission counts only in its defined form.
example : mayStoreShared (store 302 false cs!"max-age=bogus") = false := by decide +kernel
example : mayStoreShared (store 302 false cs!"max-age") = false := by decide +kernel
example : mayStoreShared (store 302 false cs!"max-age=\"60\"") = true := by decide +kernel
example : mayStoreShared (store 200 true cs!"public=x") = false := by decide +kernel
example : mayStoreShared (store 200 true cs!"s-maxage=bogus") = false := by decide +kernel
example : mayStoreShared (store 200 true cs!"must-revalidate=1") = false := by decide +kernel
-- A qualified `private` must name at least one field; otherwise it reads as unqualified.
example : mayStoreShared (store 200 false cs!"private=\"\"") = false := by decide +kernel
example : mayStoreShared (store 200 false cs!"private=\"a b\"") = false := by
  decide +kernel
example : mayStoreShared (store 200 false cs!"private=\"a, b\"") = true := by decide +kernel
-- An invalid `s-maxage` decides (stale); `max-age` is not consulted.
example : explicitLifetime .first (directives cs!"s-maxage=x, max-age=60") none =
    some none := by decide +kernel
-- A cache that implements must-understand and understands the status ignores no-store.
example : mayStoreShared { store 200 false cs!"must-understand, no-store, max-age=60" with
    statusUnderstood := true, implementsMustUnderstand := true } = true := by decide +kernel
example : mayStoreShared { store 200 false cs!"must-understand, no-store, max-age=60" with
    implementsMustUnderstand := true } = false := by decide +kernel
-- Any unqualified `private` among duplicates forbids.
example : mayStoreShared (store 200 false cs!"private, private=\"a\"") = false := by
  decide +kernel
-- A malformed restriction is not the RFC directive; the conservative reading still honors it.
example : mayStoreShared (store 200 false cs!"no-store=1") = true := by decide +kernel
example : mayStoreSharedWith true (store 200 false cs!"no-store=1") = false := by
  decide +kernel
example : mayStoreShared (store 200 false cs!"must-understand=1, max-age=60") = true := by
  decide +kernel
example : mayStoreSharedWith true (store 200 false cs!"must-understand=1, max-age=60") =
    false := by decide +kernel

/-! ## §3.3 incomplete and partial-content responses -/

/-- `store`, for a cache that understands the status, supports `Range` and `Content-Range`, and
understands the range unit. -/
def rangeStore (status : Nat) (cc : List Char) : StoreInput :=
  { store status false cc with
    statusUnderstood := true, supportsRange := true, rangeUnitUnderstood := true }

-- A 206 that meets every prerequisite may be stored.
example : mayStoreShared (rangeStore 206 cs!"") = true := by decide +kernel
example : mayStoreShared (rangeStore 206 cs!"max-age=60") = true := by decide +kernel
-- An understood 206 is not enough: the cache must support Range and Content-Range and understand
-- the range unit.
example : mayStoreShared { rangeStore 206 cs!"" with supportsRange := false } = false := by
  decide +kernel
example : mayStoreShared { rangeStore 206 cs!"max-age=60" with rangeUnitUnderstood := false } =
    false := by decide +kernel
example : mayStoreShared { rangeStore 206 cs!"max-age=60" with statusUnderstood := false } =
    false := by decide +kernel
-- A 206 is stored as if it were an incomplete 200: the request is a GET and the entire header
-- section has been received.
example : mayStoreShared { rangeStore 206 cs!"" with methodIsGet := false } = false := by
  decide +kernel
example : mayStoreShared { rangeStore 206 cs!"" with received := .partialHeader } = false := by
  decide +kernel
example : mayStoreShared { rangeStore 206 cs!"" with received := .incomplete } = true := by
  decide +kernel
-- An incomplete 200 to a GET may be stored once the entire header section has been received.
example : mayStoreShared { rangeStore 200 cs!"" with received := .incomplete } = true := by
  decide +kernel
example : mayStoreShared { rangeStore 200 cs!"" with received := .partialHeader } = false := by
  decide +kernel
example : mayStoreShared { rangeStore 200 cs!"" with
    received := .incomplete, supportsRange := false } = false := by decide +kernel
example : mayStoreShared { rangeStore 200 cs!"" with
    received := .incomplete, rangeUnitUnderstood := false } = false := by decide +kernel
-- Only a response to a GET with status 200 (or 206) may be stored incomplete.
example : mayStoreShared { rangeStore 200 cs!"max-age=60" with
    received := .incomplete, methodIsGet := false } = false := by decide +kernel
example : mayStoreShared { rangeStore 404 cs!"" with received := .incomplete } = false := by
  decide +kernel
-- The conservative reading applies §3.3 too.
example : mayStoreSharedWith true { rangeStore 200 cs!"" with received := .partialHeader } =
    false := by decide +kernel
-- A complete response with another status needs neither range support nor a GET: a response to
-- HEAD, or to a POST with explicit freshness and a matching Content-Location
-- (`methodAllowsCaching` stays true).
example : mayStoreShared { store 200 false cs!"max-age=60" with methodIsGet := false } = true := by
  decide +kernel
example : mayStoreShared { store 200 false cs!"" with methodIsGet := false } = true := by
  decide +kernel

/-! ## §5.2.1.5 request no-store -/

-- A request no-store forbids storage at a cache that implements it, whatever the response says.
example : mayStoreShared { store 200 false cs!"public, max-age=60" with
    requestCacheControl := cs!"no-store" } = false := by decide +kernel
example : mayStoreShared { store 200 false cs!"must-understand, max-age=60" with
    statusUnderstood := true, implementsMustUnderstand := true,
    requestCacheControl := cs!"No-Store, max-age=0" } = false := by decide +kernel
-- Request directives are advisory (§5.2.1): a cache that does not implement no-store may store.
example : mayStoreShared { store 200 false cs!"max-age=60" with
    requestCacheControl := cs!"no-store", implementsRequestNoStore := false } = true := by
  decide +kernel
-- Other request directives do not bear on storing.
example : mayStoreShared { store 200 false cs!"max-age=60" with
    requestCacheControl := cs!"no-cache, max-age=0, only-if-cached" } = true := by decide +kernel
-- A malformed request no-store is not the RFC directive; the conservative reading honors it.
example : mayStoreShared { store 200 false cs!"max-age=60" with
    requestCacheControl := cs!"no-store=1" } = true := by decide +kernel
example : mayStoreSharedWith true { store 200 false cs!"max-age=60" with
    requestCacheControl := cs!"no-store=1" } = false := by decide +kernel

/-! ## §4.1 Vary -/

example : varyMatch cs!"Accept-Encoding" [(cs!"accept-encoding", cs!"gzip")]
    [(cs!"Accept-Encoding", cs!"gzip")] = true := by decide +kernel
example : varyMatch cs!"Accept-Encoding" [(cs!"accept-encoding", cs!"gzip")]
    [(cs!"accept-encoding", cs!"br")] = false := by decide +kernel
-- "*" never matches.
example : varyMatch cs!"*" [] [] = false := by decide +kernel
-- An absent field matches only an absent field.
example : varyMatch cs!"Cookie" [] [(cs!"cookie", cs!"")] = false := by decide +kernel
example : varyMatch cs!"Cookie" [] [] = true := by decide +kernel
-- Tabs are OWS in a list.
example : varyMembers cs!"Accept,\tCookie" = [cs!"Accept", cs!"Cookie"] := by
  decide +kernel

end Rfc9111Cache.Examples.Spec
