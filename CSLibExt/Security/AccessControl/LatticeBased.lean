/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Mathlib.Basic.Finite.Defs

/-!
# Lattice-based access control

Security labels lie in a finite lattice, ordered by `≤` (may flow to), so `b` dominates `a`
when `a ≤ b`. Subject and object labels are fixed (tranquillity). Clearance alone permits
login at any label at most the user's clearance, even if no subject has that label. For a
particular subject, evaluate this rule at its label.
A read is permitted only downwards or at the same label; a liberal write only upwards or at
the same label; a strict write only at the same label. The read and write rules constrain
permission relations without granting access or modeling discretionary access control.

A subject's permitted read from one object and write to another give an upward flow from
source to destination. Copying along it preserves low equivalence at every observer level.

## References

* Sylvia Osborn, Ravi Sandhu and Qamar Munawer, *Configuring Role-Based Access Control to
  Enforce Mandatory and Discretionary Access Control Policies*, ACM Transactions on Information
  and System Security 3(2):85–106, 2000, §3, pp. 90–91, Definitions 2–5 (the security lattice,
  tranquillity and access rules), and §4.1, pp. 92–93 (the clearance rule for login).
-/

@[expose] public section

namespace Cslib.Security.AccessControl

variable {User Subject Object Level : Type*} [Lattice Level]

/-- **Lattice-based access control.** Let user clearances and fixed subject and object labels
lie in a finite lattice of security labels with dominance `≥` and join `⊔`. For every user `u`
and every requested lattice label `ℓ`, `mayLoginAt u ℓ` holds exactly when `ℓ ≤ clearance u`,
including labels that no subject uses. Eligibility to run a subject `s` is the special case
`mayLoginAt u (subjectLabel s)`. For every subject `s` and object `o`, a permitted read implies
that the object label is at most the subject label. A permitted write implies that the subject
label is at most the object label in liberal mode (`strict = false`), and that the labels are
equal in strict mode (`strict = true`). These implications do not grant reads or writes; in
particular, empty read or write relations satisfy their respective rules vacuously. There is no
requirement that a user actually log in or that users, subjects or objects be finite or nonempty.

Source: Osborn, Sandhu and Munawer, §3, pp. 90–91, Definitions 2–5, and §4.1, pp. 92–93
(clearance eligibility). -/
def SatisfiesLatticeAccessControl [Finite Level]
    (subjectLabel : Subject → Level) (objectLabel : Object → Level)
    (clearance : User → Level) (mayLoginAt : User → Level → Prop)
    (canRead canWrite : Subject → Object → Prop) (strict : Bool) : Prop :=
  (∀ u ℓ, mayLoginAt u ℓ ↔ ℓ ≤ clearance u) ∧
  (∀ s o, canRead s o → objectLabel o ≤ subjectLabel s) ∧
  ∀ s o, canWrite s o →
    if strict then subjectLabel s = objectLabel o else subjectLabel s ≤ objectLabel o

variable {subjectLabel : Subject → Level} {objectLabel : Object → Level} {clearance : User → Level}
  {mayLoginAt : User → Level → Prop} {canRead canWrite : Subject → Object → Prop}
  {strict : Bool}

/-- **Access control in terms of dominance.** On a finite lattice, login eligibility at every
requested label and read permission are subject to their respective dominance conditions. A
permitted write always requires the destination to dominate the subject; strict mode additionally
requires the subject to dominate the destination. -/
theorem satisfiesLatticeAccessControl_iff [Finite Level] :
    SatisfiesLatticeAccessControl subjectLabel objectLabel clearance mayLoginAt
      canRead canWrite strict ↔
    (∀ u ℓ, mayLoginAt u ℓ ↔ ℓ ≤ clearance u) ∧
    (∀ s o, canRead s o → objectLabel o ≤ subjectLabel s) ∧
    ∀ s o, canWrite s o →
      subjectLabel s ≤ objectLabel o ∧ (strict = true → objectLabel o ≤ subjectLabel s) := by
  constructor
  · rintro ⟨hlogin, hread, hwrite⟩
    refine ⟨hlogin, hread, fun s o hw => ?_⟩
    have h := hwrite s o hw
    cases strict
    · exact ⟨h, by simp⟩
    · change subjectLabel s = objectLabel o at h
      exact ⟨h.le, fun _ => h.ge⟩
  · rintro ⟨hlogin, hread, hwrite⟩
    refine ⟨hlogin, hread, fun s o hw => ?_⟩
    obtain ⟨hle, hge⟩ := hwrite s o hw
    cases strict
    · exact hle
    · exact le_antisymm hle (hge rfl)

/-- **Copying along a permitted read and write preserves low equivalence.** Suppose labels lie
in a finite lattice, the policy satisfies lattice-based access control in either write mode,
and one subject may read `src` and write `dst`. If two stores of arbitrary values on a type of
objects with decidable equality are low equivalent at level `ℓ`, then in each store copying
`src` into `dst` leaves the two stores low equivalent at `ℓ`. -/
theorem SatisfiesLatticeAccessControl.lowEquiv_update_of_read_write [Finite Level]
    [DecidableEq Object] {Value : Type*}
    (h : SatisfiesLatticeAccessControl subjectLabel objectLabel clearance mayLoginAt
      canRead canWrite strict) {s : Subject} {src dst : Object}
    (hr : canRead s src) (hw : canWrite s dst) {ℓ : Level} {σ₁ σ₂ : Object → Value}
    (hσ : InformationFlow.LowEquiv objectLabel ℓ σ₁ σ₂) :
    InformationFlow.LowEquiv objectLabel ℓ
      (Function.update σ₁ dst (σ₁ src)) (Function.update σ₂ dst (σ₂ src)) := by
  obtain ⟨_, hread, hwrite⟩ := satisfiesLatticeAccessControl_iff.mp h
  have hflow := (hread s src hr).trans (hwrite s dst hw).1
  exact hσ.update fun hdst => InformationFlow.lowEquiv_iff.mp hσ src (hflow.trans hdst)

end Cslib.Security.AccessControl
