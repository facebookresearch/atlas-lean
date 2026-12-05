/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Base64Url

/-!
# JWS-signed JWTs: compact form, ES256, and the `aud`, `exp`, `nbf` claims

RFC 7515 §7.1 / §5.2: exactly two periods and three base64url segments; the signing input is
the first two segments as received. RFC 7518 §3.4: an ES256 signature is exactly 64 octets.
RFC 7519 §4.1.3–4.1.5 and §2 (NumericDate: seconds, not necessarily an integer). JSON values
are `JVal`; the JSON parser is a parameter of every user of this module.
-/

namespace Jose.Jwt

/-- A parsed JSON value. Object members are listed once (duplicates resolved by the parser,
RFC 7515 §4 / RFC 7519 §4; `lookup` reads the first). `int n` is an integer literal; `num m e` is any other
number, of value `m · 10^e` (a JSON number is a finite decimal, RFC 7159 §6). -/
inductive JVal
  | str (s : List UInt8)
  | int (n : Int)
  | num (m e : Int)
  | bool (b : Bool)
  | null
  | arr (vs : List JVal)
  | obj (kvs : List (List UInt8 × JVal))

/-- Member lookup in a JSON object. -/
def lookup (kvs : List (List UInt8 × JVal)) (k : String) : Option JVal :=
  (kvs.find? (·.1 = octets k)).map (·.2)

/-- `v` is the string `s`. -/
def strIs : Option JVal → List UInt8 → Bool
  | some (.str t), s => t = s
  | _, _ => false

theorem strIs_iff {v : Option JVal} {s : List UInt8} : strIs v s = true ↔ v = some (.str s) := by
  match v with
  | some (.str t) => simp [strIs]
  | some (.int _) | some (.num _ _) | some (.bool _) | some .null | some (.arr _) | some (.obj _)
  | none => simp [strIs]

/-- RFC 7515 §7.1 and §5.2 steps 1–2: the three segments of a compact JWS, as received, when
each is base64url (RFC 7515 §2: no padding, no other characters; canonical final bits, the
strict choice RFC 4648 §3.5 permits). -/
def compactJws (t : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) :=
  match splitDots t with
  | [h, c, s] =>
    if (B64.decode h).isSome ∧ (B64.decode c).isSome ∧ (B64.decode s).isSome then
      some (h, c, s)
    else none
  | _ => none

/-- A compact JWS is its three segments joined by periods, so its JWS Signing Input
(RFC 7515 §5.2 step 8) `h ++ dot :: c` is the token up to its second period. -/
theorem compactJws_eq {t h c s : List UInt8} (e : compactJws t = some (h, c, s)) :
    t = h ++ dot :: (c ++ dot :: s) := by
  have hs : splitDots t = [h, c, s] := by
    unfold compactJws at e
    split at e
    · next h' c' s' heq =>
      split at e
      · cases e; exact heq
      · cases e
    · cases e
  have ht := intercalate_splitBy dot t
  change List.intercalate [dot] (splitDots t) = t at ht
  rw [hs] at ht
  rw [← ht]
  simp [List.intercalate]

/-- RFC 7518 §3.4 step 1: an ES256 signature value is exactly 64 octets. -/
def es256Length (sig : List UInt8) : Prop := sig.length = 64

/-- RFC 7519 §4.1.3's shape and membership parts: `aud` is one string or an array of strings,
and the token is rejected unless the recipient's identifier is among them (StringOrURI validity
is not checked). -/
def audOk (aud : JVal) (expected : List UInt8) : Bool :=
  match aud with
  | .str s => s = expected
  | .arr vs => vs.all (fun v => match v with | .str _ => true | _ => false) &&
      vs.any (fun v => match v with | .str s => s = expected | _ => false)
  | _ => false

/-- RFC 7519 §4.1.3 with `aud` optional: an absent `aud` passes. -/
def audValid (aud : Option JVal) (expected : List UInt8) : Bool := (aud.map (audOk · expected)).getD true

/-- The value of a JSON number as a fraction `p / q`, `q > 0`; `none` for a non-number. -/
def numVal : JVal → Option (Int × Nat)
  | .int n => some (n, 1)
  | .num m e => if 0 ≤ e then some (m * 10 ^ e.toNat, 1) else some (m, 10 ^ (-e).toNat)
  | _ => none

/-- The NumericDate `v` is after the second `t` (`t < v`). -/
def after (v : JVal) (t : Int) : Prop := ∃ p q, numVal v = some (p, q) ∧ t * q < p

/-- The NumericDate `v` is at or before the second `t` (`v ≤ t`). -/
def atOrBefore (v : JVal) (t : Int) : Prop := ∃ p q, numVal v = some (p, q) ∧ p ≤ t * q

/-- The NumericDate `v` lies in `[t - w, t + w]`. -/
def within (v : JVal) (t : Int) (w : Nat) : Prop :=
  ∃ p q, numVal v = some (p, q) ∧ (t - w) * q ≤ p ∧ p ≤ (t + w) * q

/-- RFC 7519 §4.1.4 (`now` before `exp`) and §4.1.5 (`now` at or after `nbf`), without leeway.
Both claims are optional; a present one must be a NumericDate. -/
def timeOk (now : Int) (exp nbf : Option JVal) : Prop :=
  (∀ v, exp = some v → after v now) ∧ (∀ v, nbf = some v → atOrBefore v now)

private theorem numVal_int {n p : Int} {q : Nat} (h : numVal (.int n) = some (p, q)) :
    p = n ∧ q = 1 := by
  simp only [numVal, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem after_int {n t : Int} : after (.int n) t ↔ t < n := by
  constructor
  · rintro ⟨p, q, hv, h⟩
    obtain ⟨rfl, rfl⟩ := numVal_int hv
    simpa using h
  · intro h; exact ⟨n, 1, rfl, by simpa using h⟩

theorem atOrBefore_int {n t : Int} : atOrBefore (.int n) t ↔ n ≤ t := by
  constructor
  · rintro ⟨p, q, hv, h⟩
    obtain ⟨rfl, rfl⟩ := numVal_int hv
    simpa using h
  · intro h; exact ⟨n, 1, rfl, by simpa using h⟩

theorem within_int {n t : Int} {w : Nat} : within (.int n) t w ↔ t - w ≤ n ∧ n ≤ t + w := by
  constructor
  · rintro ⟨p, q, hv, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := numVal_int hv
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨n, 1, rfl, by simpa using h1, by simpa using h2⟩

end Jose.Jwt
