/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5322Mailbox.Spec.Mailbox

/-!
# The author domain (RFC 7489 §3.1 and §6.6.1)

DMARC evaluates the RFC5322.From domain (§3.1). §6.6.1: a message "typically needs to contain
exactly one RFC5322.From domain". A From: field whose addresses name more than one domain is
"typically rejected", or else checked once per domain with the strictest policy applied; either
way it has no single author domain, which is what `.multiple` records. Several addresses in one
domain have that one domain, compared ASCII case-insensitively. A domain literal names no DNS
domain, so it has no DMARC policy. Domains are ASCII here: §6.6.1's conversion of a UTF-8 domain
to an A-label is not modeled (the grammar of `Spec.Mailbox` accepts only ASCII anyway).
-/

namespace Rfc5322

/-- The author domain a From: field body determines. -/
inductive Author where
  /-- One author domain, as the first mailbox writes it. -/
  | ok (domain : List Char)
  /-- The value is not a mailbox-list (§3.6.2). -/
  | invalid
  /-- A mailbox's domain is a domain literal. -/
  | noDomainName
  /-- Mailboxes in more than one domain. -/
  | multiple
  deriving DecidableEq, Repr

/-- ASCII case-insensitive equality of domain names. -/
def sameDomain (a b : List Char) : Bool := lowerAll a == lowerAll b

/-- The author domain of a list of mailbox domains. A domain literal anywhere wins over a
disagreement between names. -/
def authorOf : List Domain → Author
  | [] => .invalid
  | .literal _ :: _ => .noDomainName
  | .name d :: rest =>
    if rest.all fun x => match x with
        | .name e => sameDomain d e
        | .literal _ => false then .ok d
    else if rest.any fun x => match x with
        | .literal _ => true
        | .name _ => false then .noDomainName
    else .multiple

/-- The author domain of a From: field body under RFC 5322 and RFC 7489. -/
def author (s : List Char) : Author :=
  match mailboxList s with
  | some ds => authorOf ds
  | none => .invalid

/-- An author domain is a domain name that some mailbox of the field writes. -/
theorem author_ok_mem {s d : List Char} (h : author s = .ok d) :
    ∃ ds, mailboxList s = some ds ∧ Domain.name d ∈ ds := by
  unfold author at h
  split at h
  · rename_i ds hds
    refine ⟨ds, hds, ?_⟩
    match ds, h with
    | [], h => simp [authorOf] at h
    | .literal _ :: _, h => simp [authorOf] at h
    | .name e :: rest, h =>
      simp only [authorOf] at h
      split at h
      · cases h; exact List.mem_cons_self
      · split at h <;> cases h
  · cases h

/-- Every mailbox of a field with an author domain names that domain, up to ASCII case. -/
theorem author_ok_all {s d : List Char} (h : author s = .ok d) :
    ∃ ds, mailboxList s = some ds ∧ ∀ x ∈ ds, ∃ e, x = .name e ∧ sameDomain d e := by
  unfold author at h
  split at h
  · rename_i ds hds
    refine ⟨ds, hds, ?_⟩
    match ds, h with
    | [], h => simp [authorOf] at h
    | .literal _ :: _, h => simp [authorOf] at h
    | .name e :: rest, h =>
      simp only [authorOf] at h
      split at h
      · rename_i hall
        cases h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨d, rfl, by simp [sameDomain]⟩
        · have := List.all_eq_true.mp hall x hx
          match x, this with
          | .name e', h' => exact ⟨e', rfl, h'⟩
          | .literal _, h' => simp at h'
      · split at h <;> cases h
  · cases h

end Rfc5322
