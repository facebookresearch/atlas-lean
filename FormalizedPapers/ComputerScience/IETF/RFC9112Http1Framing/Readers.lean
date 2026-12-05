/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9112Http1Framing.Lists

/-!
# Framing readers and RFC 9112 section 6.3

Theorems about `PermittedFraming` and the two readers of section 11.2:

* `permitted_unique`: section 6.3 permits at most one framing for a message.
* `tePreferring_iff`: when `Transfer-Encoding` is present, the reader that follows section 6.3
  precedence accepts exactly the permitted framing, and rejects exactly when rejection is
  required (section 6.3 item 4, or a field section that `fieldsRefused` refuses).
* `readers_agree`: on field lines that `fieldsRefused` accepts, with digit-only, identical
  `Content-Length` values and `Transfer-Encoding: chunked` values, and not both headers, the
  `Content-Length`-preferring reader and the section 6.3 reader accept with the same framing, and
  that framing is permitted. `Examples/Spec.lean` shows that the premise excluding both headers
  is needed.
* `rejected_of_invalid_cl`, `rejected_of_request_te`: the two cases in which section 6.3
  requires rejection admit no framing; `rejected_of_refused`: neither does a field section that
  section 5.1 or RFC 9110 section 5.5 refuses.
-/

set_option autoImplicit false

namespace Rfc9112

/-- A message has at most one permitted framing. -/
theorem permitted_unique (ctx : Ctx) (fs : List Field) (f g : Framing)
    (hf : PermittedFraming ctx fs f) (hg : PermittedFraming ctx fs g) : f = g := by
  unfold PermittedFraming at hf hg
  split at hf
  · exact hf.elim
  rename_i hr
  simp only [hr, Bool.false_eq_true, ite_false] at hg
  split at hf
  · rename_i h; rw [h] at hg; simp only at hg; rw [hf, hg]
  · rename_i h
    rw [h] at hg
    simp only at hg
    split at hf
    · rename_i hte
      simp only [hte, ite_true] at hg
      split at hf
      · rename_i hc; simp only [hc, ite_true] at hg; rw [hf, hg]
      · rename_i hc; simp only [hc] at hg; rw [hf.2, hg.2]
    · rename_i hte
      simp only [hte] at hg
      split at hf <;> rename_i hcl <;> simp only [hcl] at hg
      · rw [hf, hg]
      · rw [hf, hg]
      · exact hf.elim
      · rw [hf, hg]

/-- RFC 9112 section 5.1 and RFC 9110 section 5.5: a field section that `fieldsRefused` refuses
admits no framing. -/
theorem rejected_of_refused (ctx : Ctx) (fs : List Field) (h : fieldsRefused ctx fs = true)
    (f : Framing) : ¬ PermittedFraming ctx fs f := by
  simp [PermittedFraming, h]

/-- Item 5: an invalid `Content-Length` without `Transfer-Encoding` admits no framing; the
message must be rejected. -/
theorem rejected_of_invalid_cl (ctx : Ctx) (fs : List Field) (hi : headerIndependent ctx = none)
    (hte : hasTE fs = false) (hcl : clStatus fs = .invalid) (f : Framing) :
    ¬ PermittedFraming ctx fs f := by
  simp [PermittedFraming, hi, hte, hcl]

/-- Item 4: a request whose final transfer coding is not chunked admits no framing. -/
theorem rejected_of_request_te (ctx : Ctx) (fs : List Field) (hi : headerIndependent ctx = none)
    (hreq : ctx.isRequest = true) (hte : hasTE fs = true) (hc : chunkedFinal fs = false)
    (f : Framing) : ¬ PermittedFraming ctx fs f := by
  simp [PermittedFraming, hi, hte, hc, hreq]

/-- With `Transfer-Encoding` present, the section 6.3 reader accepts exactly the permitted
framing: nothing for a refused field section (`fieldsRefused`), otherwise chunked when chunked is
the final coding, read-until-close for a response and rejection for a request (item 4).
`Content-Length` is ignored (item 3). -/
theorem tePreferring_iff (ctx : Ctx) (fs : List Field) (hte : hasTE fs = true) (f : Framing) :
    tePreferring ctx fs = some f ↔ PermittedFraming ctx fs f := by
  unfold tePreferring PermittedFraming
  by_cases hr : fieldsRefused ctx fs = true
  · simp [hr]
  simp only [hr, Bool.false_eq_true, ite_false]
  split
  · simp [eq_comm]
  · simp only [hte, ite_true, teFraming]
    by_cases hc : chunkedFinal fs = true
    · simp [hc, eq_comm]
    · simp only [hc, Bool.false_eq_true, ite_false]
      cases h : ctx.isRequest <;> simp [eq_comm]

/-- On field lines that `fieldsRefused` accepts, whose `Content-Length` values are identical
digit strings and whose `Transfer-Encoding` values are `chunked` (in any letter case), and that
do not carry both headers, the `Content-Length`-preferring reader and the section 6.3 reader
accept with the same framing, and section 6.3 permits it. -/
theorem readers_agree (ctx : Ctx) (fs : List Field) (hok : fieldsRefused ctx fs = false)
    (hcl : ∀ v ∈ valuesOf fs contentLengthName, isDigits v = true)
    (hsame : ∀ v ∈ valuesOf fs contentLengthName, ∀ w ∈ valuesOf fs contentLengthName, v = w)
    (hte : ∀ v ∈ valuesOf fs transferEncodingName, eqFold v chunkedName = true)
    (hboth : ¬ (hasCL fs = true ∧ hasTE fs = true)) :
    ∃ f, clPreferring ctx fs = some f ∧ tePreferring ctx fs = some f ∧
      PermittedFraming ctx fs f := by
  unfold clPreferring tePreferring PermittedFraming
  simp only [hok, Bool.false_eq_true, ite_false]
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  · by_cases ht : hasTE fs = true
    · have hnocl : valuesOf fs contentLengthName = [] := by
        cases h : valuesOf fs contentLengthName with
        | nil => rfl
        | cons v vs => exact absurd ⟨by simp [hasCL, h], ht⟩ hboth
      obtain ⟨hfin, hany⟩ := chunkedFinal_of fs hte ht
      refine ⟨.chunked, ?_, ?_, ?_⟩
      · simp [hnocl, ht, hany, teFraming]
      · simp [ht, hfin, teFraming]
      · simp [ht, hfin]
    · simp only [Bool.not_eq_true] at ht
      simp only [ht, Bool.false_eq_true, ite_false]
      cases hv : valuesOf fs contentLengthName with
      | nil =>
        have hs : clStatus fs = .absent := by unfold clStatus; rw [hv]
        refine ⟨defaultFraming ctx, rfl, rfl, ?_⟩
        simp [hs, defaultFraming]
      | cons v vs =>
        have hd : isDigits v = true := hcl v (by simp [hv])
        have hlast : ∀ w, (v :: vs).getLast? = some w → w = v := fun w hw =>
          hsame w (hv ▸ List.mem_of_getLast? hw) v (by simp [hv])
        cases hw : (v :: vs).getLast? with
        | none => simp at hw
        | some w =>
          have hwv := hlast w hw
          subst hwv
          have hst := clStatus_digits fs w vs hv (fun x hx => hcl x (hv ▸ hx))
            (fun x hx => hsame x (by rw [hv]; exact List.mem_cons_of_mem _ hx) w (by simp [hv]))
          refine ⟨.length (decimal w), ?_, ?_, ?_⟩
          · simp [clValueFraming, hd]
          · simp [clValueFraming, hd]
          · rcases hst with hst | hst <;> simp [hst]

end Rfc9112
