/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# OAuth 2.0 redirection URI matching (RFC 6749, RFC 9700, RFC 8252)

RFC 6749 §3.1.2:

> The redirection endpoint URI MUST be an absolute URI as defined by
> [RFC3986] Section 4.3. [...] The endpoint URI MUST NOT include a
> fragment component.

RFC 6749 §3.1.2.3 has the authorization server compare a request's `redirect_uri` with a
registered full redirection URI "using simple string comparison as defined in [RFC3986]
Section 6.2.1". RFC 9700 §4.1.3 makes exact matching mandatory:

> When comparing client redirect URIs against pre-registered URIs,
> authorization servers MUST utilize exact string matching. This
> measure contributes to the prevention of leakage of authorization
> codes and access tokens (see Section 4.1). It can also help to
> detect mix-up attacks (see Section 4.4).

with one exception, the RFC 8252 §7.3 loopback port: "The authorization server MUST allow any
port to be specified at the time of the request for loopback IP redirect URIs". RFC 6749 §4.1.3
binds the token request to the authorization request's `redirect_uri`.

URIs are octet strings, parsed with the RFC 3986 development (`Rfc3986Uri.split`,
`Rfc3986Uri.validAbsoluteUri`, `Rfc3986Uri.parseAuthority`).
-/

namespace Rfc6749.Redirect

open Rfc3986Uri
open scoped Rfc3986Uri

/-- RFC 6749 §3.1.2: the redirection endpoint URI is an RFC 3986 §4.3 `absolute-URI`
(`scheme ":" hier-part [ "?" query ]`), so in particular it has no fragment component. -/
def endpointOK (u : Bytes) : Bool := validAbsoluteUri u

/-- RFC 6749 §3.1.2.3 and RFC 3986 §6.2.1: simple string comparison, octet for octet. -/
def simpleEq (a b : Bytes) : Bool := decide (a = b)

/-- The two loopback IP literal hosts of RFC 8252 §7.3, `127.0.0.1` and `[::1]`. -/
def isLoopbackHost (h : Bytes) : Bool :=
  decide (h = ascii "127.0.0.1") || decide (h = ascii "[::1]")

/-- RFC 8252 §7.3, a loopback IP redirect URI: an absolute `http` URI (the scheme compared
case-insensitively, RFC 3986 §3.1) whose authority is a loopback IP literal with an optional
port and no userinfo. Returns the URI's decomposition with the authority reduced to its host,
that is, with the port removed; `none` for any other URI. -/
def loopbackKey? (u : Bytes) : Option Components :=
  let c := split u
  if validAbsoluteUri u then
    match c.scheme, c.authority with
    | some s, some a =>
      if lowerAscii s = ascii "http" then
        match parseAuthority a with
        | some au =>
          if au.userinfo = none ∧ isLoopbackHost au.host = true then
            some { c with authority := some au.host }
          else none
        | none => none
      else none
    | _, _ => none
  else none

/-- RFC 9700 §4.1.3 with RFC 8252 §7.3: the request's `redirect_uri` `r` matches a registered
URI when it equals one exactly or, for a native app (`nativeApp`), when both are loopback IP
redirect URIs equal up to the port. -/
def redirectMatches (nativeApp : Bool) (registered : List Bytes) (r : Bytes) : Bool :=
  registered.any fun g =>
    simpleEq g r ||
      (nativeApp &&
        match loopbackKey? g, loopbackKey? r with
        | some a, some b => decide (a = b)
        | _, _ => false)

/-- RFC 6749 §4.1.3: "ensure that the "redirect_uri" parameter is present if the
"redirect_uri" parameter was included in the initial authorization request [...], and if
included ensure that their values are identical." -/
def tokenRedirectOK (issuedFor presented : Option Bytes) : Bool :=
  match issuedFor with
  | none => true
  | some r => decide (presented = some r)

/-! ## Theorems -/

theorem simpleEq_iff (a b : Bytes) : simpleEq a b = true ↔ a = b := by
  simp [simpleEq]

/-- A web client (no loopback exception) matches exactly the registered strings. -/
theorem redirectMatches_false_iff (registered : List Bytes) (r : Bytes) :
    redirectMatches false registered r = true ↔ r ∈ registered := by
  simp [redirectMatches, simpleEq]

/-- The general case: an exact match, or for a native app two loopback IP redirect URIs with
the same port-free decomposition. -/
theorem redirectMatches_iff (nativeApp : Bool) (registered : List Bytes) (r : Bytes) :
    redirectMatches nativeApp registered r = true ↔
      ∃ g ∈ registered, g = r ∨
        (nativeApp = true ∧ ∃ k, loopbackKey? g = some k ∧ loopbackKey? r = some k) := by
  unfold redirectMatches
  rw [List.any_eq_true]
  apply exists_congr; intro g
  apply and_congr_right; intro _
  rw [Bool.or_eq_true, simpleEq_iff]
  apply or_congr_right
  rw [Bool.and_eq_true]
  apply and_congr_right; intro _
  cases hg : loopbackKey? g <;> cases hr : loopbackKey? r <;> simp [eq_comm]

/-- A loopback key keeps everything but the port: the scheme as written, the path, the query
and the absence of a fragment are those of the URI, and the host is a loopback IP literal. -/
theorem loopbackKey?_spec {u : Bytes} {k : Components} (h : loopbackKey? u = some k) :
    validAbsoluteUri u = true ∧ k.scheme = (split u).scheme ∧ k.path = (split u).path ∧
      k.query = (split u).query ∧ k.fragment = none ∧
      ∃ host, k.authority = some host ∧ isLoopbackHost host = true ∧
        ∃ a au, (split u).authority = some a ∧ parseAuthority a = some au ∧ au.host = host ∧
          au.userinfo = none := by
  unfold loopbackKey? at h
  simp only at h
  split at h
  · rename_i hv
    have hf : (split u).fragment = none := by
      unfold validAbsoluteUri at hv
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      exact hv.2
    split at h
    · rename_i s a hs ha
      split at h
      · split at h
        · rename_i au hau
          split at h
          · rename_i hu
            cases h
            exact ⟨hv, rfl, rfl, rfl, hf, au.host, rfl, hu.2, a, au, ha, hau, rfl, hu.1⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Matching never moves a redirect: whenever the request matches, some registered URI has
the request's scheme as written, path, query and (absent) fragment, and either equals the
request or shares its loopback host, differing at most in the port. -/
theorem redirectMatches_same_but_port (nativeApp : Bool) (registered : List Bytes) (r : Bytes)
    (h : redirectMatches nativeApp registered r = true) :
    ∃ g ∈ registered, g = r ∨
      ((split g).scheme = (split r).scheme ∧ (split g).path = (split r).path ∧
        (split g).query = (split r).query ∧ (split g).fragment = none ∧
        (split r).fragment = none ∧
        ∃ host, isLoopbackHost host = true ∧
          ∃ ag ar ug ur, (split g).authority = some ag ∧ (split r).authority = some ar ∧
            parseAuthority ag = some ug ∧ parseAuthority ar = some ur ∧
            ug.host = host ∧ ur.host = host ∧ ug.userinfo = none ∧ ur.userinfo = none) := by
  obtain ⟨g, hg, hor⟩ := (redirectMatches_iff _ _ _).mp h
  refine ⟨g, hg, ?_⟩
  rcases hor with heq | ⟨_, k, hkg, hkr⟩
  · exact Or.inl heq
  · right
    obtain ⟨_, sg, pg, qg, fg, hostg, hag, hlg, ag, ug, hsag, hpg, hhg, hug⟩ := loopbackKey?_spec hkg
    obtain ⟨_, sr, pr, qr, fr, hostr, har, _, ar, ur, hsar, hpr, hhr, hur⟩ := loopbackKey?_spec hkr
    have hfg : (split g).fragment = none := by
      have := (loopbackKey?_spec hkg).1
      unfold validAbsoluteUri at this
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact this.2
    have hfr : (split r).fragment = none := by
      have := (loopbackKey?_spec hkr).1
      unfold validAbsoluteUri at this
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact this.2
    have hh : hostg = hostr := by
      rw [hag] at har; exact Option.some.inj har
    subst hh
    exact ⟨sg.symm.trans sr, pg.symm.trans pr, qg.symm.trans qr, hfg, hfr, hostg, hlg,
      ag, ar, ug, ur, hsag, hsar, hpg, hpr, hhg, hhr, hug, hur⟩

/-- RFC 6749 §4.1.3 as a proposition. -/
theorem tokenRedirectOK_iff (issuedFor presented : Option Bytes) :
    tokenRedirectOK issuedFor presented = true ↔ ∀ r, issuedFor = some r → presented = some r := by
  cases issuedFor <;> simp [tokenRedirectOK]

end Rfc6749.Redirect
