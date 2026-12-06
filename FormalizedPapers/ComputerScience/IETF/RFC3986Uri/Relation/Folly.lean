/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Model.Folly
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Facts
import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Iri

/-!
# Relation: folly `Uri` and `uriEscape` against RFC 3986

* `tryFromString_valid`: on every RFC-valid `scheme://authority path ?query
  #fragment` whose port value fits `uint16_t`, folly's parse returns the RFC
  components (scheme lowercased). folly's fields are plain strings, so an
  absent and an empty query (or fragment) both read as empty, and port 0 reads
  as no port.
* `tryUriUnescape_uriEscape`: unescaping inverts escaping in all three modes.
* Divergences, as kernel-checked witnesses: RFC-invalid authorities accepted,
  with the userinfo ending at the first `@`; any bytes between brackets accepted
  as an IP literal and returned by `hostname()` without them; ports above 65535
  rejected; an empty userinfo or password read as none.
-/

namespace Rfc3986Uri.Folly

theorem isSchemeChar_eq (c : UInt8) : isSchemeChar c = isSchemeByte c := by
  revert c; apply forall_uint8; decide +kernel

/-- `parseHostAndPort` returns the RFC host and port digits of a valid
`host [":" port]`. -/
theorem parseHostAndPort_valid (h : Bytes) (p : Option Bytes) (hh : validHost h = true)
    (hp : ∀ d, p = some d → ∀ b ∈ d, isDigit b = true) :
    parseHostAndPort (h ++ portPart p) = some (h, p.getD []) := by
  have hport : ∀ x xs, portPart p = x :: xs → x = 58 := by
    intro x xs hx; cases p <;> simp_all [portPart]
  rcases validHost_cases h hh with ⟨inner, rfl, hi⟩ | hn
  · have hin : ∀ b ∈ inner, (b != 93) = true := by
      intro b hb; have := delim_facts b (ipLitByte_facts b (hi b hb)); simpa using this.2.2.2.2.2.2.2
    have e := @scan_append (· != 93) inner (93 :: portPart p) hin (by intro x xs hx; simp at hx; simp [hx.1])
    have hs : 91 :: (inner ++ [93]) ++ portPart p = 91 :: (inner ++ 93 :: portPart p) := by simp
    have hdw : (91 :: (inner ++ 93 :: portPart p)).dropWhile (· != 93) = 93 :: portPart p := by
      rw [List.dropWhile_cons_of_pos (by decide)]; exact e.2
    have htw : (91 :: (inner ++ 93 :: portPart p)).takeWhile (· != 93) = 91 :: inner := by
      rw [List.takeWhile_cons_of_pos (by decide), e.1]
    rw [hs]
    unfold parseHostAndPort
    simp only [List.head?_cons, beq_self_eq_true, ite_true, hdw, htw]
    cases hpe : p with
    | none => simp [portPart]
    | some d => simp [portPart, List.all_eq_true.mpr (hp d hpe)]
  · have hne : ∀ b ∈ h, (!(b == 91 || b == 58)) = true := by
      intro b hb
      have h1 := hn b hb
      have := delim_facts b h1.1
      simp [this.2.2.2.2.2.2.1, h1.2]
    have e := @scan_append (fun c => !(c == 91 || c == 58)) h (portPart p) hne
      (by intro x xs hx; have := hport x xs hx; subst this; decide)
    have hhead : (h ++ portPart p).head? ≠ some 91 := by
      cases h with
      | nil =>
        cases p <;> simp [portPart]
      | cons x xs =>
        have := delim_facts x (hn x (by simp)).1
        simpa using this.2.2.2.2.2.2.1
    unfold parseHostAndPort
    simp only [show ((h ++ portPart p).head? == some 91) = false from by simpa using hhead,
      Bool.false_eq_true, ite_false, e.1, e.2]
    cases hpe : p with
    | none => simp [portPart]
    | some d => simp [portPart, List.all_eq_true.mpr (hp d hpe)]

/-- What folly returns for a valid URI: absent and empty query and fragment
both become the empty string, as `Uri`'s `std::string` fields cannot tell them
apart. -/
def expected (u : HierUri) : Uri :=
  { scheme := lowerAscii u.scheme
    username := (u.auth.userinfo.getD []).takeWhile (· != 58)
    password := ((u.auth.userinfo.getD []).dropWhile (· != 58)).drop 1
    host := u.auth.host
    hasAuthority := true
    port := match u.auth.port with | some d => portValue d | none => 0
    path := u.path
    query := u.query.getD []
    fragment := u.fragment.getD [] }

/-- Conformance: folly decomposes every valid URI into its RFC 3986
components, provided the port value fits `uint16_t`. -/
theorem tryFromString_valid (u : HierUri) (hv : u.valid = true)
    (hport : ∀ d, u.auth.port = some d → portValue d ≤ 65535) :
    tryFromString u.render = .ok (expected u) := by
  have F := validFacts u hv
  obtain ⟨c0, cs, hS, hc0, hcs⟩ := F.scheme_head
  have hA := authRender_bytes u F
  have hQ := queryPart_bytes u F
  -- the scheme ends at the first `:`
  have e1 := @scan_append (· != 58) u.scheme (58 :: 47 :: 47 :: (u.auth.render ++ u.tail))
    (fun x hx => by simpa using (F.scheme_bytes x hx).2) (by intro x xs h; simp at h; simp [h.1])
  -- the fragment starts at the first `#`
  have e2 := @scan_append (· != 35) (47 :: 47 :: (u.auth.render ++ (u.path ++ queryPart u.query)))
    (fragPart u.fragment)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | rfl | hx | hx | hx
      · decide
      · decide
      · simpa using (hA x hx).2.2.1
      · simpa using (F.path_bytes x hx).2.1
      · simpa using (hQ x hx).1)
    (by intro x xs h; have := fragPart_head _ x xs h; subst this; decide)
  -- the query starts at the first `?`
  have e3 := @scan_append (· != 63) (47 :: 47 :: (u.auth.render ++ u.path)) (queryPart u.query)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | rfl | hx | hx
      · decide
      · decide
      · simpa using (hA x hx).2.1
      · simpa using (F.path_bytes x hx).1)
    (by intro x xs h; have := queryPart_head _ x xs h; subst this; decide)
  -- the authority ends at the first `/`
  have e4 := @scan_append (· != 47) u.auth.render u.path
    (by intro x hx; simpa using (hA x hx).1)
    (by
      intro x xs h
      rcases F.path_head with hp | hp
      · rw [hp] at h; simp at h
      · rw [h] at hp; simp at hp; subst hp; decide)
  have hcs' : cs.all isSchemeChar = true := by
    simp only [List.all_eq_true]; intro b hb; rw [isSchemeChar_eq]; exact hcs b hb
  -- userinfo and host
  have hparse : splitAuthority u.auth.render =
      some (u.auth.userinfo, u.auth.host, u.auth.port.getD []) := by
    unfold splitAuthority
    have hhp := parseHostAndPort_valid u.auth.host u.auth.port F.host F.port
    have hno : ∀ b ∈ u.auth.host ++ portPart u.auth.port, (b != 64) = true := by
      intro b hb
      simp only [List.mem_append] at hb
      rcases hb with hb | hb
      · simpa using (validHost_noDelim _ F.host b hb).1
      · cases hp : u.auth.port with
        | none => simp [hp, portPart] at hb
        | some d =>
          simp only [hp, portPart, List.mem_cons] at hb
          rcases hb with rfl | hb
          · decide
          · simpa using (delim_facts b (digit_facts b (F.port d hp b hb)).1).1
    rw [Authority.render_eq]
    cases hu : u.auth.userinfo with
    | none =>
      have e := @scan_append (· != 64) (u.auth.host ++ portPart u.auth.port) [] hno (by simp)
      simp only [userinfoPart, List.nil_append, List.append_nil] at e ⊢
      rw [e.2]
      simp [hhp]
    | some ui =>
      have hui : ∀ b ∈ ui, (b != 64) = true := by
        intro b hb; simpa using (delim_facts b (F.userinfo ui hu b hb)).1
      have e := @scan_append (· != 64) ui (64 :: (u.auth.host ++ portPart u.auth.port)) hui
        (by intro x xs h; simp at h; simp [h.1])
      simp only [userinfoPart, List.append_assoc, List.cons_append,
        List.nil_append] at e ⊢
      rw [e.1, e.2]
      simp [hhp]
  rw [HierUri.render_eq]
  unfold tryFromString
  simp only [e1.1, e1.2]
  rw [hS]
  simp only [hc0, hcs', Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [← hS]
  have tailEq : 47 :: 47 :: (u.auth.render ++ u.tail) =
      47 :: 47 :: (u.auth.render ++ (u.path ++ queryPart u.query)) ++ fragPart u.fragment := by
    simp [HierUri.tail]
  rw [tailEq, e2.1, e2.2, fragPart_drop1]
  have midEq : 47 :: 47 :: (u.auth.render ++ (u.path ++ queryPart u.query)) =
      47 :: 47 :: (u.auth.render ++ u.path) ++ queryPart u.query := by
    simp
  rw [midEq, e3.1, e3.2, queryPart_drop1]
  simp only [e4.1, e4.2]
  rw [hparse]
  cases hp : u.auth.port with
  | none => simp [expected, hp]
  | some d =>
    have hv' := hport d hp
    by_cases hd : d = []
    · subst hd; simp [expected, hp, portValue]
    · have : toUInt16 d = some (portValue d) := by
        show (if portValue d ≤ 65535 then some (portValue d) else none) = some (portValue d)
        exact ite_eq_left hv'
      simp [expected, hp, hd, this]

/-! ## `uriEscape` / `tryUriUnescape` -/

theorem escapeClass_le_two (m : EscapeMode) (c : UInt8) (h : escapeClass c ≤ m.val) :
    escapeClass c ≤ 2 := by
  revert c h; cases m <;> (apply forall_uint8; decide +kernel)

theorem escapeClass_pct (c : UInt8) (h : escapeClass c ≤ 2) : c ≠ 37 ∧ c ≠ 43 := by
  revert c h; apply forall_uint8; decide +kernel

theorem hexVal_hexDigit_hi (b : UInt8) : Cslib.Encoding.PercentEncoding.hexVal (hexDigit (b >>> 4)) = some (b >>> 4) := by
  revert b; apply forall_uint8; decide +kernel

theorem hexVal_hexDigit_lo (b : UInt8) : Cslib.Encoding.PercentEncoding.hexVal (hexDigit (b &&& 15)) = some (b &&& 15) := by
  revert b; apply forall_uint8; decide +kernel

theorem tryUriUnescape_cons_of_ne (m : EscapeMode) {c : UInt8} (h1 : c ≠ 37) (h2 : c ≠ 43)
    (rest : Bytes) : tryUriUnescape m (c :: rest) = (c :: ·) <$> tryUriUnescape m rest := by
  rw [tryUriUnescape.eq_def]; split <;> simp_all

/-- Unescaping in the same mode inverts escaping, for every byte string. -/
theorem tryUriUnescape_uriEscape (m : EscapeMode) (s : Bytes) :
    tryUriUnescape m (uriEscape m s) = some s := by
  induction s with
  | nil => rfl
  | cons c rest ih =>
    simp only [uriEscape]
    by_cases h1 : escapeClass c ≤ m.val
    · have hm : escapeClass c ≤ 2 := escapeClass_le_two m c h1
      obtain ⟨hp, hplus⟩ := escapeClass_pct c hm
      simp [h1, tryUriUnescape_cons_of_ne m hp hplus, ih]
    · by_cases h2 : (m == .query && escapeClass c == 3) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨rfl, h3⟩ := h2
        have hc : c = 32 := by revert c h3; apply forall_uint8; decide +kernel
        subst hc
        simp [h3, EscapeMode.val, tryUriUnescape, ih]
      · simp only [h1, ite_false, h2, Bool.false_eq_true]
        simp [escapeTriplet, tryUriUnescape, hexVal_hexDigit_hi, hexVal_hexDigit_lo,
          Pct.nibbles_recombine, ih]

/-! ## Divergences (kernel-checked witnesses) -/

/-- Lax authority: `a@b@c` is not an RFC authority (`@` is in neither
`userinfo` nor `host`), yet folly accepts it and ends the userinfo at the first
`@`, giving host `b@c`. -/
theorem first_at_host :
    parseAuthority (ascii "a@b@evil.com") = none ∧
    (tryFromString (ascii "http://a@b@evil.com/")).toOption.map Uri.host =
      some (ascii "b@evil.com") := by
  decide +kernel

/-- Lax IP literal: folly accepts any bytes between brackets; `host()` keeps
the brackets but `hostname()` (what `getaddrinfo` callers use) returns the
inner name. -/
theorem bracket_hostname :
    validHost (ascii "[evil.com]") = false ∧
    (tryFromString (ascii "http://[evil.com]/")).toOption.map Uri.host = some (ascii "[evil.com]") ∧
    (tryFromString (ascii "http://[evil.com]/")).toOption.map Uri.hostname =
      some (ascii "evil.com") := by
  decide +kernel

/-- Ports are `uint16_t`: an RFC-valid port above 65535 is an error, and port
`0` is indistinguishable from no port. -/
theorem port_limits :
    (match tryFromString (ascii "http://h:65536/") with
      | .error .invalidPort => true
      | _ => false) = true ∧
    (tryFromString (ascii "http://h:0/")).toOption.map Uri.port =
      (tryFromString (ascii "http://h/")).toOption.map Uri.port := by
  decide +kernel

/-- Valid authorities folly's plain-string fields cannot tell apart: no userinfo
and an empty one, and a password left empty after `:` and none. -/
theorem userinfo_collapse :
    (tryFromString (ascii "http://@h/")).toOption.isSome ∧
    (tryFromString (ascii "http://@h/")).toOption = (tryFromString (ascii "http://h/")).toOption ∧
    (tryFromString (ascii "http://u:@h/")).toOption.isSome ∧
    (tryFromString (ascii "http://u:@h/")).toOption = (tryFromString (ascii "http://u@h/")).toOption := by
  decide +kernel
end Rfc3986Uri.Folly
