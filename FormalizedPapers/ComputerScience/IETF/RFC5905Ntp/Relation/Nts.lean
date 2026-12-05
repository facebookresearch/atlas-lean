/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Model.Nts
import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Relation.Header

/-!
# Relation: NTS request checks vs RFC 8915 §5.6 and §5.7

`scan_sound`: when the server's structural scan accepts, the fields before the first
authenticator hold exactly one Unique Identifier (at least 32 octets) and exactly one
cookie, the scan returns their bodies, the authenticator index, and the number of valid
cleartext placeholders; so the number of cookies the server seals, `min (1 + placeholders)
32`, never exceeds one plus that count (`response_cookies_le`). §5.7's bound counts the
encrypted placeholders too, so it holds a fortiori; that last step is not a theorem here.
The scan enforces identifier, cookie,
placeholders in the authenticated prefix, so a request whose cookie precedes its
identifier is rejected (`order_rejected`); whether §5.7 requires that order is ambiguous.
The §5.6 Additional Padding rule is not enforced (`padding_not_enforced`); in the witness
the response outgrows its request by 12 octets (`padding_growth`); a general bound would
need length laws for the abstract cipher, which are not modeled. `response_le_request` is
a length lemma whose premises (an authenticator body of at least 36 octets, as the rule
implies for AES-SIV; word-aligned cookies of the request cookie's length; at most
1 + placeholders cookies) are hypotheses; it is not composed with `processNTSRequest`.
-/

namespace Ntp.Relation

open Ntp Ntp.Spec Ntp.Go

theorem ids_eq : Go.uniqueIdentifier = Spec.uniqueIdentifier ∧ Go.ntsCookie = Spec.ntsCookie ∧
    Go.ntsCookiePlaceholder = Spec.cookiePlaceholder ∧
    Go.ntsAuthenticator = Spec.ntsAuthenticator := ⟨rfl, rfl, rfl, rfl⟩

theorem padTo4_eq (n : Nat) : padTo4 n = pad4 n := by
  unfold padTo4 pad4; rw [and_three]; omega

/-- `ParseAuthenticatorBody` agrees with `authFields`: Figure 4's lengths and positions, the
padding octets unchecked (accepting nonzero ones is divergence 8). -/
theorem parseAuthenticatorBody_eq (body : List UInt8) :
    (parseAuthenticatorBody body).toOption = authFields body := by
  match body with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | a :: b :: c :: d :: rest =>
    simp only [parseAuthenticatorBody, authFields, authenticatorHeaderLen, padTo4_eq,
      List.length_cons, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero]
    rw [ite_eq_right (by omega)]
    by_cases h : pad4 (beNat [a, b]) + pad4 (beNat [c, d]) ≤ rest.length
    · rw [ite_eq_right (by omega), ite_eq_left h]
      simp only [Except.toOption]
      rw [← List.drop_drop]
      rfl
    · rw [ite_eq_left (by omega), ite_eq_right h]; rfl

/-- The encoder's output parses back to the same nonce and ciphertext. -/
theorem parse_marshalAuthenticatorBody {nonce ct body : List UInt8}
    (h : marshalAuthenticatorBody nonce ct = .ok body) :
    parseAuthenticatorBody body = .ok (nonce, ct) := by
  unfold marshalAuthenticatorBody at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i h1 h2
      simp only [Except.ok.injEq] at h
      subst h
      have hn : beNat (beBytes 2 nonce.length) = nonce.length := by
        rw [beNat_beBytes]; exact Nat.mod_eq_of_lt (by simp; omega)
      have hc : beNat (beBytes 2 ct.length) = ct.length := by
        rw [beNat_beBytes]; exact Nat.mod_eq_of_lt (by simp; omega)
      have l2 : ∀ x, (beBytes 2 x).length = 2 := fun x => length_beBytes 2 x
      have hpn := pad4_ge nonce.length
      have hpc := pad4_ge ct.length
      simp only [padTo4_eq]
      have hz1 : (zeros (pad4 nonce.length - nonce.length)).length =
          pad4 nonce.length - nonce.length := by simp [zeros]
      have hP : (beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
          zeros (pad4 nonce.length - nonce.length)).length = 4 + pad4 nonce.length := by
        simp only [List.length_append, l2, hz1]; omega
      have hQ : (beBytes 2 nonce.length ++ beBytes 2 ct.length).length = 4 := by
        simp only [List.length_append, l2]
      generalize hB : beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
        zeros (pad4 nonce.length - nonce.length) ++ ct ++
        zeros (pad4 ct.length - ct.length) = B
      have e1 : B.take 2 = beBytes 2 nonce.length := by
        rw [← hB]; simp only [List.append_assoc]; exact List.take_left' (l2 _)
      have e2 : (B.drop 2).take 2 = beBytes 2 ct.length := by
        rw [← hB]; simp only [List.append_assoc]
        rw [List.drop_left' (l2 _)]; exact List.take_left' (l2 _)
      have e3 : B.length = 4 + pad4 nonce.length + pad4 ct.length := by
        rw [← hB]; simp [l2, zeros]; omega
      have e4 : (B.drop 4).take nonce.length = nonce := by
        rw [← hB]
        rw [show beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
            zeros (pad4 nonce.length - nonce.length) ++ ct ++
            zeros (pad4 ct.length - ct.length) =
          (beBytes 2 nonce.length ++ beBytes 2 ct.length) ++ (nonce ++
            (zeros (pad4 nonce.length - nonce.length) ++ ct ++
            zeros (pad4 ct.length - ct.length))) by simp only [List.append_assoc]]
        rw [List.drop_left' hQ]; exact List.take_left
      have e5 : (B.drop (4 + pad4 nonce.length)).take ct.length = ct := by
        rw [← hB]
        rw [show beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
            zeros (pad4 nonce.length - nonce.length) ++ ct ++
            zeros (pad4 ct.length - ct.length) =
          (beBytes 2 nonce.length ++ beBytes 2 ct.length ++ nonce ++
            zeros (pad4 nonce.length - nonce.length)) ++ (ct ++
            zeros (pad4 ct.length - ct.length)) by simp only [List.append_assoc]]
        rw [List.drop_left' hP]; exact List.take_left
      unfold parseAuthenticatorBody authenticatorHeaderLen
      dsimp only
      rw [ite_eq_right (by omega), e1, hn, e2, hc, padTo4_eq, padTo4_eq, ite_eq_right (by omega), e4, e5]

/-! ## The scan -/

theorem countType_append (t : Nat) (l : List ExtField) (e : ExtField) :
    countType t (l ++ [e]) = countType t l + (if e.type = t then 1 else 0) := by
  unfold countType
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : e.type = t
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem validPlaceholders_append (l : List ExtField) (e : ExtField) (n : Nat) :
    validPlaceholders (l ++ [e]) n = validPlaceholders l n +
      (if e.type = Spec.cookiePlaceholder ∧ e.body.length = n then 1 else 0) := by
  unfold validPlaceholders
  rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h : e.type = Spec.cookiePlaceholder ∧ e.body.length = n
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem countType_zero {t : Nat} {l : List ExtField} (h : countType t l = 0) :
    ∀ e ∈ l, e.type ≠ t := by
  induction l with
  | nil => intro e he; cases he
  | cons x xs ih =>
    intro e he
    unfold countType at h
    rw [List.filter_cons] at h
    by_cases hx : x.type = t
    · rw [decide_eq_true hx] at h
      exact absurd h (by rw [ite_eq_left rfl, List.length_cons]; exact Nat.succ_ne_zero _)
    · rw [decide_eq_false hx] at h
      rcases List.mem_cons.mp he with rfl | he
      · exact hx
      · exact ih h e he

theorem validPlaceholders_zero {l : List ExtField} (n : Nat)
    (h : countType Spec.cookiePlaceholder l = 0) : validPlaceholders l n = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := countType_zero h x (by simp)
    have ht : countType Spec.cookiePlaceholder xs = 0 := by
      unfold countType at h ⊢; rw [List.filter_cons, decide_eq_false hx] at h; exact h
    unfold validPlaceholders
    rw [List.filter_cons, decide_eq_false (fun h' => hx h'.1)]
    exact ih ht

/-- What the scan's state records about the fields `done` it has passed. -/
def ScanInv (done : List ExtField) (st : ScanState) : Prop :=
  (st.seenUID = true ↔ countType Spec.uniqueIdentifier done = 1) ∧
  countType Spec.uniqueIdentifier done ≤ 1 ∧
  (st.seenCookie = true ↔ countType Spec.ntsCookie done = 1) ∧
  countType Spec.ntsCookie done ≤ 1 ∧
  (st.seenCookie = true → st.seenUID = true) ∧
  (∀ e ∈ done, e.type = Spec.uniqueIdentifier → e.body = st.uid ∧ 32 ≤ e.body.length) ∧
  (∀ e ∈ done, e.type = Spec.ntsCookie → e.body = st.cookie) ∧
  (st.seenCookie = false → countType Spec.cookiePlaceholder done = 0) ∧
  st.placeholders = validPlaceholders done st.cookie.length

theorem scanInv_init : ScanInv [] ScanState.init := by
  simp [ScanInv, ScanState.init, countType, validPlaceholders]

theorem types_distinct :
    Spec.uniqueIdentifier ≠ Spec.ntsCookie ∧ Spec.uniqueIdentifier ≠ Spec.cookiePlaceholder ∧
      Spec.uniqueIdentifier ≠ Spec.ntsAuthenticator ∧ Spec.ntsCookie ≠ Spec.cookiePlaceholder ∧
      Spec.ntsCookie ≠ Spec.ntsAuthenticator ∧ Spec.cookiePlaceholder ≠ Spec.ntsAuthenticator := by
  decide

theorem prefix_cons {e : ExtField} {rest : List ExtField} (h : e.type ≠ Spec.ntsAuthenticator) :
    authenticatedPrefix (e :: rest) = e :: authenticatedPrefix rest := by
  simp [authenticatedPrefix, h]

theorem prefix_auth {e : ExtField} {rest : List ExtField} (h : e.type = Spec.ntsAuthenticator) :
    authenticatedPrefix (e :: rest) = [] := by
  simp [authenticatedPrefix, h]

theorem scanLoop_uid {e : ExtField} {rest : List ExtField} {i : Nat} {st : ScanState}
    (t : e.type = Spec.uniqueIdentifier) : scanLoop (e :: rest) i st =
      if st.seenUID || st.seenCookie then .error .extensionOrder
      else if e.body.length < 32 then .error .shortUniqueID
      else scanLoop rest (i + 1) { st with uid := e.body, seenUID := true } := by
  simp only [scanLoop, ite_eq_left (show e.type = Go.uniqueIdentifier from t)]

theorem scanLoop_cookie {e : ExtField} {rest : List ExtField} {i : Nat} {st : ScanState}
    (t : e.type = Spec.ntsCookie) : scanLoop (e :: rest) i st =
      if !st.seenUID || st.seenCookie then .error .extensionOrder
      else scanLoop rest (i + 1) { st with cookie := e.body, seenCookie := true } := by
  have t1 : ¬ e.type = Go.uniqueIdentifier := by rw [t]; decide
  simp only [scanLoop, ite_eq_right t1, ite_eq_left (show e.type = Go.ntsCookie from t)]

theorem scanLoop_placeholder {e : ExtField} {rest : List ExtField} {i : Nat}
    {st : ScanState} (t : e.type = Spec.cookiePlaceholder) : scanLoop (e :: rest) i st =
      if !st.seenCookie then .error .extensionOrder
      else if e.body.length = st.cookie.length then
        scanLoop rest (i + 1) { st with placeholders := st.placeholders + 1 }
      else scanLoop rest (i + 1) st := by
  have t1 : ¬ e.type = Go.uniqueIdentifier := by rw [t]; decide
  have t2 : ¬ e.type = Go.ntsCookie := by rw [t]; decide
  simp only [scanLoop, ite_eq_right t1, ite_eq_right t2,
    ite_eq_left (show e.type = Go.ntsCookiePlaceholder from t)]

theorem scanLoop_auth {e : ExtField} {rest : List ExtField} {i : Nat} {st : ScanState}
    (t : e.type = Spec.ntsAuthenticator) : scanLoop (e :: rest) i st =
      if !st.seenCookie then .error .missingCookie else .ok (st, some i) := by
  have t1 : ¬ e.type = Go.uniqueIdentifier := by rw [t]; decide
  have t2 : ¬ e.type = Go.ntsCookie := by rw [t]; decide
  have t3 : ¬ e.type = Go.ntsCookiePlaceholder := by rw [t]; decide
  simp only [scanLoop, ite_eq_right t1, ite_eq_right t2, ite_eq_right t3,
    ite_eq_left (show e.type = Go.ntsAuthenticator from t)]

theorem scanLoop_other {e : ExtField} {rest : List ExtField} {i : Nat} {st : ScanState}
    (t1 : ¬ e.type = Spec.uniqueIdentifier) (t2 : ¬ e.type = Spec.ntsCookie)
    (t3 : ¬ e.type = Spec.cookiePlaceholder) (t4 : ¬ e.type = Spec.ntsAuthenticator) :
    scanLoop (e :: rest) i st = scanLoop rest (i + 1) st := by
  simp only [scanLoop, ite_eq_right (show ¬ e.type = Go.uniqueIdentifier from t1),
    ite_eq_right (show ¬ e.type = Go.ntsCookie from t2),
    ite_eq_right (show ¬ e.type = Go.ntsCookiePlaceholder from t3),
    ite_eq_right (show ¬ e.type = Go.ntsAuthenticator from t4)]

theorem count_zero_of {b : Bool} {n : Nat} (hb : b = false) (h : b = true ↔ n = 1)
    (h1 : n ≤ 1) : n = 0 := by
  have : ¬ n = 1 := fun hn => by rw [← h] at hn; rw [hb] at hn; contradiction
  omega

/-- The loop preserves `ScanInv` up to the first authenticator, whose index it returns. -/
theorem scanLoop_inv : ∀ (efs : List ExtField) (i : Nat) (st : ScanState)
    (done : List ExtField), ScanInv done st → ∀ st' j,
    scanLoop efs i st = .ok (st', some j) →
    ScanInv (done ++ authenticatedPrefix efs) st' ∧ j = i + (authenticatedPrefix efs).length ∧
      (authenticatedPrefix efs).length < efs.length ∧ st'.seenCookie = true := by
  intro efs
  induction efs with
  | nil => intro i st done _ st' j h; simp [scanLoop] at h
  | cons e rest ih =>
    intro i st done hinv st' j h
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := types_distinct
    obtain ⟨hu, hu1, hc, hc1, hcu, huid, hck, hph, hpl⟩ := hinv
    have step : ∀ st1, ScanInv (done ++ [e]) st1 → e.type ≠ Spec.ntsAuthenticator →
        scanLoop rest (i + 1) st1 = .ok (st', some j) →
        ScanInv (done ++ authenticatedPrefix (e :: rest)) st' ∧
          j = i + (authenticatedPrefix (e :: rest)).length ∧
          (authenticatedPrefix (e :: rest)).length < (e :: rest).length ∧
          st'.seenCookie = true := by
      intro st1 hi hne hl
      obtain ⟨a1, a2, a3, a4⟩ := ih (i + 1) st1 (done ++ [e]) hi st' j hl
      rw [prefix_cons hne]
      exact ⟨by simpa using a1, by simp [a2]; omega, by simp; omega, a4⟩
    by_cases t1 : e.type = Spec.uniqueIdentifier
    · rw [scanLoop_uid t1] at h
      split at h
      · contradiction
      · rename_i hs
        split at h
        · contradiction
        · rename_i hl
          have hsu : st.seenUID = false := by simp at hs; exact hs.1
          have hsc : st.seenCookie = false := by simp at hs; exact hs.2
          have hu0 := count_zero_of hsu hu hu1
          refine step _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [t1]; exact d3) h
          · simp [countType_append, t1, hu0]
          · simp [countType_append, t1, hu0]
          · simp only [countType_append, t1, ite_eq_right d1, Nat.add_zero]; exact hc
          · simp only [countType_append, t1, ite_eq_right d1, Nat.add_zero]; exact hc1
          · intro _; rfl
          · intro x hx htx
            rcases List.mem_append.mp hx with hx | hx
            · exact absurd htx (countType_zero hu0 x hx)
            · simp at hx; subst hx; exact ⟨rfl, by omega⟩
          · intro x hx htx
            rcases List.mem_append.mp hx with hx | hx
            · exact hck x hx htx
            · simp at hx; subst hx; exact absurd htx (by rw [t1]; exact d1)
          · intro hs'
            simp only [countType_append, t1, ite_eq_right d2, Nat.add_zero]
            exact hph hs'
          · simp only [validPlaceholders_append, t1]
            rw [ite_eq_right (by intro h; exact d2 h.1)]; simpa using hpl
    by_cases t2 : e.type = Spec.ntsCookie
    · rw [scanLoop_cookie t2] at h
      split at h
      · contradiction
      · rename_i hs
        have hsu : st.seenUID = true := by simp at hs; exact hs.1
        have hsc : st.seenCookie = false := by simp at hs; exact hs.2
        have hc0 := count_zero_of hsc hc hc1
        have h0 := hph hsc
        have hz : ∀ n, validPlaceholders done n = 0 := fun n => validPlaceholders_zero n h0
        refine step _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rw [t2]; exact d5) h
        · simp only [countType_append, t2, ite_eq_right (Ne.symm d1), Nat.add_zero]; exact hu
        · simp only [countType_append, t2, ite_eq_right (Ne.symm d1), Nat.add_zero]; exact hu1
        · simp [countType_append, t2, hc0]
        · simp [countType_append, t2, hc0]
        · intro _; exact hsu
        · intro x hx htx
          rcases List.mem_append.mp hx with hx | hx
          · exact huid x hx htx
          · simp at hx; subst hx; exact absurd htx (by rw [t2]; exact Ne.symm d1)
        · intro x hx htx
          rcases List.mem_append.mp hx with hx | hx
          · exact absurd htx (countType_zero hc0 x hx)
          · simp at hx; subst hx; rfl
        · intro hs'; simp at hs'
        · simp only [validPlaceholders_append, t2]
          rw [ite_eq_right (by intro h; exact d4 h.1), hz, hpl, hz]
    by_cases t3 : e.type = Spec.cookiePlaceholder
    · rw [scanLoop_placeholder t3] at h
      split at h
      · contradiction
      · rename_i hs
        have hsc : st.seenCookie = true := by simpa using hs
        have base : ∀ st1 : ScanState, st1.uid = st.uid → st1.cookie = st.cookie →
            st1.seenUID = st.seenUID → st1.seenCookie = st.seenCookie →
            st1.placeholders = validPlaceholders (done ++ [e]) st.cookie.length →
            ScanInv (done ++ [e]) st1 := by
          intro st1 e1 e2 e3 e4 e5
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [countType_append, t3, ite_eq_right (Ne.symm d2), Nat.add_zero, e3]; exact hu
          · simp only [countType_append, t3, ite_eq_right (Ne.symm d2), Nat.add_zero]; exact hu1
          · simp only [countType_append, t3, ite_eq_right (Ne.symm d4), Nat.add_zero, e4]; exact hc
          · simp only [countType_append, t3, ite_eq_right (Ne.symm d4), Nat.add_zero]; exact hc1
          · rw [e4, e3]; exact hcu
          · intro x hx htx
            rcases List.mem_append.mp hx with hx | hx
            · rw [e1]; exact huid x hx htx
            · simp at hx; subst hx; exact absurd htx (by rw [t3]; exact Ne.symm d2)
          · intro x hx htx
            rcases List.mem_append.mp hx with hx | hx
            · rw [e2]; exact hck x hx htx
            · simp at hx; subst hx; exact absurd htx (by rw [t3]; exact Ne.symm d4)
          · intro hs'; rw [e4, hsc] at hs'; contradiction
          · rw [e5, e2]
        have hne : e.type ≠ Spec.ntsAuthenticator := by rw [t3]; exact d6
        split at h
        · rename_i hl
          exact step { st with placeholders := st.placeholders + 1 }
            (base _ rfl rfl rfl rfl (by
              simp only [validPlaceholders_append, t3, hl]; simp [hpl])) hne h
        · rename_i hl
          exact step st (base st rfl rfl rfl rfl (by
            simp only [validPlaceholders_append, t3]; simp [hl, hpl])) hne h
    by_cases t4 : e.type = Spec.ntsAuthenticator
    · rw [scanLoop_auth t4] at h
      split at h
      · contradiction
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [prefix_auth t4]
        exact ⟨by simpa using ⟨hu, hu1, hc, hc1, hcu, huid, hck, hph, hpl⟩, by simp,
          by simp, by simpa using hs⟩
    · rw [scanLoop_other t1 t2 t3 t4] at h
      refine step st ⟨?_, ?_, ?_, ?_, hcu, ?_, ?_, ?_, ?_⟩ t4 h
      · simp only [countType_append, ite_eq_right t1, Nat.add_zero]; exact hu
      · simp only [countType_append, ite_eq_right t1, Nat.add_zero]; exact hu1
      · simp only [countType_append, ite_eq_right t2, Nat.add_zero]; exact hc
      · simp only [countType_append, ite_eq_right t2, Nat.add_zero]; exact hc1
      · intro x hx htx
        rcases List.mem_append.mp hx with hx | hx
        · exact huid x hx htx
        · simp at hx; subst hx; exact absurd htx t1
      · intro x hx htx
        rcases List.mem_append.mp hx with hx | hx
        · exact hck x hx htx
        · simp at hx; subst hx; exact absurd htx t2
      · intro hs'
        simp only [countType_append, ite_eq_right t3, Nat.add_zero]; exact hph hs'
      · simp only [validPlaceholders_append]
        rw [ite_eq_right (by intro h; exact t3 h.1)]; simpa using hpl

/-- When the scan accepts, the authenticated cleartext fields satisfy `RequestShape`, a
partial pre-cryptographic invariant (it allows fields after the first authenticator and
says nothing of AEAD verification), and the scan hands back the Unique Identifier, the
cookie, the authenticator's index and the number of valid placeholders. -/
theorem scan_sound {efs : List ExtField} {st : ScanState} {i : Nat}
    (h : scan efs = .ok (st, i)) :
    RequestShape efs ∧ i = (authenticatedPrefix efs).length ∧
      (∀ e ∈ authenticatedPrefix efs, e.type = Spec.uniqueIdentifier → e.body = st.uid) ∧
      (∀ e ∈ authenticatedPrefix efs, e.type = Spec.ntsCookie → e.body = st.cookie) ∧
      st.placeholders = validPlaceholders (authenticatedPrefix efs) st.cookie.length := by
  unfold scan at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i st0 idx hl
      split at h
      · contradiction
      · rename_i hsu
        split at h
        · contradiction
        · rename_i hsc
          split at h
          · contradiction
          · rename_i j
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨⟨hu, hu1, hc, hc1, _, huid, hck, _, hpl⟩, hj, hlt, _⟩ :=
              scanLoop_inv efs 0 ScanState.init [] scanInv_init st0 j hl
            simp only [List.nil_append, Nat.zero_add] at *
            have su : st0.seenUID = true := by simpa using hsu
            have sc : st0.seenCookie = true := by simpa using hsc
            refine ⟨⟨hlt, hu.mp su, hc.mp sc, fun e he ht => (huid e he ht).2⟩, hj,
              fun e he ht => (huid e he ht).1, hck, hpl⟩

/-- §5.7: "The number of NTS Cookie extension fields included ... MUST NOT exceed one plus
the number of valid NTS Cookie Placeholder extension fields included in the request." Here
the count is the scan's cleartext valid placeholders, which §5.7's valid placeholders
include. -/
theorem response_cookies_le {efs : List ExtField} {st : ScanState} {i : Nat}
    (h : scan efs = .ok (st, i)) :
    min (1 + st.placeholders) maxResponseCookies ≤
      1 + validPlaceholders (authenticatedPrefix efs) st.cookie.length := by
  rw [(scan_sound h).2.2.2.2]; omega

/-! ## Divergences -/

/-- A 32-octet Unique Identifier, a 100-octet cookie, an authenticator body. -/
def uidEF : ExtField := ⟨Spec.uniqueIdentifier, zeros 32⟩
/-- A cookie field with a 100-octet body. -/
def cookieEF : ExtField := ⟨Spec.ntsCookie, zeros 100⟩

/-- Divergence (interpretation): a request whose cookie precedes its Unique Identifier has
the fields §5.7 lists, though not in Figure 5's order, and the scan rejects it. -/
theorem order_rejected :
    let efs := [cookieEF, uidEF, ⟨Spec.ntsAuthenticator, zeros 36⟩]
    RequestShape efs ∧ scan efs = .error .extensionOrder := by
  decide

/-- The authenticator of a client that sends a 1-octet nonce and a 16-octet tag with no
Additional Padding: `[0, 1, 0, 16]`, the nonce padded to 4, the tag. -/
def shortNonceBody : List UInt8 := [0, 1, 0, 16] ++ [7, 0, 0, 0] ++ zeros 16

/-- Divergence (conformance, §5.6 MUST): the scan, the authenticator parse and the nonce
length check accept the 1-octet-nonce authenticator for AEAD 15, but §5.6 requires 12
octets of Additional Padding (N_REQ 16 − N_LEN 4), and "servers MUST enforce this requirement by discarding
any packet that does not conform to it". -/
theorem padding_not_enforced :
    scan [uidEF, cookieEF, ⟨Spec.ntsAuthenticator, shortNonceBody⟩] =
        .ok (⟨zeros 32, zeros 100, 0, true, true⟩, 2) ∧
      parseAuthenticatorBody shortNonceBody = .ok ([7], zeros 16) ∧
      nonceSizeOK 15 [7] = true ∧ ¬ PaddingOK 15 shortNonceBody := by
  decide

/-- Length lemma for §5.6's rationale, AES-SIV ids (N_REQ 16, 16-octet tag): with an
authenticator body of at least 4 + 16 + 16 octets (what the padding rule gives for an empty
plaintext), `n ≤ 1 + k` cookies of word-aligned length `c` (the request's cookie length; the
keystore issues 68, 100 or 164 octets), the response, a Unique Identifier echo and an
authenticator with a 16-octet nonce over the cookies, is no larger than the request. The
sizes are hypotheses; the lemma is not composed with `processNTSRequest`. -/
theorem response_le_request (u c k n authLen : Nat) (hc : c % 4 = 0) (hn : n ≤ 1 + k)
    (hauth : 4 + 16 + 16 ≤ authLen) :
    48 + efLen u + efLen (4 + 16 + (16 + n * efLen c)) ≤
      48 + efLen u + (1 + k) * efLen c + efLen authLen := by
  have h1 : efLen c = c + 4 := by unfold efLen; rw [pad4_eq_self hc]; omega
  have h2 : (16 + n * (c + 4)) % 4 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod]; simp [show (c + 4) % 4 = 0 by omega]
  have h3 : efLen (4 + 16 + (16 + n * (c + 4))) = 4 + 4 + 16 + (16 + n * (c + 4)) := by
    unfold efLen; rw [pad4_eq_self (by omega)]; omega
  have h4 := pad4_ge authLen
  have h5 : n * (c + 4) ≤ (1 + k) * (c + 4) := Nat.mul_le_mul_right _ hn
  rw [h1, h3]; unfold efLen; omega

/-- Without the rule: the `shortNonceBody` request (32-octet identifier, 100-octet cookie,
no placeholders) is 216 octets; the reply with one 100-octet cookie and a 16-octet nonce
is 228. -/
theorem padding_growth :
    48 + efLen 32 + efLen 100 + efLen shortNonceBody.length = 216 ∧
      48 + efLen 32 + efLen (4 + 16 + (16 + 1 * efLen 100)) = 228 := by
  decide

/-! ## The Unique Identifier echo -/

theorem exists_of_countType {t : Nat} {l : List ExtField} (h : countType t l = 1) :
    ∃ u ∈ l, u.type = t := by
  unfold countType at h
  match hf : l.filter (fun e => decide (e.type = t)) with
  | [] => rw [hf] at h; exact absurd h (by decide)
  | u :: _ =>
    have hu : u ∈ l.filter (fun e => decide (e.type = t)) := by rw [hf]; exact List.mem_cons_self
    rw [List.mem_filter] at hu
    exact ⟨u, hu.1, of_decide_eq_true hu.2⟩

/-- §5.7: every response the server builds is the request's Unique Identifier, echoed octet
for octet, followed by the authenticator. -/
theorem processNTSRequest_echo {c : Crypto} {req resp : Packet} {efs : List ExtField}
    (h : processNTSRequest c req resp = .ok efs) :
    ∃ u ∈ authenticatedPrefix req.extensionFields, u.type = Spec.uniqueIdentifier ∧
      ∃ body, efs = [⟨Spec.uniqueIdentifier, u.body⟩, ⟨Spec.ntsAuthenticator, body⟩] := by
  unfold processNTSRequest at h
  split at h
  · contradiction
  · rename_i st idx hs
    obtain ⟨hshape, _, huid, _, _⟩ := scan_sound hs
    obtain ⟨u, hu, hut⟩ := exists_of_countType hshape.2.1
    refine ⟨u, hu, hut, ?_⟩
    rw [huid u hu hut]
    repeat (first | contradiction | (split at h) | (dsimp only at h))
    rename_i body _
    injection h with h
    exact ⟨body, by rw [← h]; rfl⟩

end Ntp.Relation
