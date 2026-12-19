/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.AccessControl.RBAC0
public import Mathlib.Order.Defs.PartialOrder

/-! # RBAC₁ role hierarchies

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Security.AccessControl

/-- RBAC₁ keeps direct user and permission assignments, fixed session
ownership, and snapshot-indexed active roles. The role partial order is
oriented from junior to senior: an active role must be below an assigned
role, not necessarily itself directly assigned.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
structure RBAC1 (User Role Permission Session Snapshot : Type*) [PartialOrder Role] where
  /-- Direct user-to-role assignment, before taking the junior closure.

  Source: Sandhu et al.,
  <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
  §4.2, Definition 2. -/
  userAssignment : User → Role → Prop
  /-- Direct permission-to-role assignment, before inheritance.

  Source: Sandhu et al.,
  <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
  §4.2, Definition 2. -/
  permissionAssignment : Permission → Role → Prop
  /-- The owner remains the same throughout the session's lifetime.

  Source: Sandhu et al.,
  <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
  §4.1–§4.2, Definitions 1–2. -/
  owner : Session → User
  /-- Active roles may vary between snapshots, subject to authorization.

  Source: Sandhu et al.,
  <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
  §4.2, Definition 2. -/
  activeRoles : Snapshot → Session → Set Role
  /-- Every active role is junior to some role directly assigned to the owner.

  Source: Sandhu et al.,
  <https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
  §4.2, Definition 2. -/
  activeRoles_authorized : ∀ t s r, r ∈ activeRoles t s →
    ∃ senior, userAssignment (owner s) senior ∧ r ≤ senior

namespace RBAC1

variable {User Role Permission Session Snapshot : Type*} [PartialOrder Role]
variable (m : RBAC1 User Role Permission Session Snapshot)

/-- A user may activate any role junior to one of their direct assignments.
Reflexivity includes roles assigned directly.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
def Authorized (u : User) (r : Role) : Prop := ∃ senior, m.userAssignment u senior ∧ r ≤ senior

/-- A role holds every permission directly assigned to it or to a junior
role. The orientation is opposite to activation of junior roles by a user.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
def Inherited (p : Permission) (r : Role) : Prop :=
  ∃ junior, m.permissionAssignment p junior ∧ junior ≤ r

/-- Closing user assignments downwards and permissions upwards yields an
RBAC₀ view with exactly the same owners and active roles. Direct assignments
remain available on the original RBAC₁ model.

Derived here to reuse the pinned RBAC₀ permission union.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
def toRBAC0 : RBAC0 User Role Permission Session Snapshot where
  userAssignment := m.Authorized
  permissionAssignment := m.Inherited
  owner := m.owner
  activeRoles := m.activeRoles
  activeRoles_assigned := m.activeRoles_authorized

/-- The effective permissions of a session are the union of the inherited
permissions of its active roles, not of all its owner's authorized roles.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
def permissions (t : Snapshot) (s : Session) : Set Permission := m.toRBAC0.permissions t s

/-- An effective permission is witnessed by a direct assignment to a role
junior to some active role of the session.

Derived here by unfolding the RBAC₀ view and permission inheritance.

Source: Sandhu, Coyne, Feinstein and Youman,
<https://csrc.nist.gov/CSRC/media/Projects/Role-Based-Access-Control/documents/sandhu96.pdf>,
§4.2, Definition 2. -/
theorem mem_permissions_iff {t : Snapshot} {s : Session} {p : Permission} :
    p ∈ m.permissions t s ↔ ∃ r ∈ m.activeRoles t s,
      ∃ junior, m.permissionAssignment p junior ∧ junior ≤ r := Iff.rfl

end RBAC1

end Cslib.Security.AccessControl
