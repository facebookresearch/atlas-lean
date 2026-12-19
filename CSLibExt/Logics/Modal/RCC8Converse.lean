/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.RCC8

/-!
# Converse relations in RCC8

Swapping the two regions preserves the four symmetric RCC8 labels and interchanges each
proper-part label with its inverse. Consequently a box for the converse label checks the
predecessors for the original label, even in a restricted family of regions.
-/

@[expose] public section

namespace Cslib.Modal.RCC8

/-- The label of an RCC8 relation after swapping the two regions. -/
def Rel.converse : Rel → Rel
  | .dc => .dc
  | .ec => .ec
  | .po => .po
  | .eq => .eq
  | .tpp => .tppi
  | .ntpp => .ntppi
  | .tppi => .tpp
  | .ntppi => .ntpp

/-- Taking the converse twice restores the original label. -/
@[simp] theorem Rel.converse_converse (r : Rel) : r.converse.converse = r := by
  cases r <;> rfl

variable {X Atom : Type*} [TopologicalSpace X]

/-- A converse label holds on an ordered pair exactly when the original label holds
on the reversed pair. -/
theorem Rel.holds_converse_iff (r : Rel) (s t : Region X) :
    r.converse.Holds s t ↔ r.Holds t s := by
  cases r with
  | dc => exact ⟨fun h => Disjoint.symm h, fun h => Disjoint.symm h⟩
  | ec =>
    exact ⟨fun h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩,
      fun h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  | po =>
    exact ⟨fun h => ⟨fun hd => h.1 hd.symm, h.2.2, h.2.1⟩,
      fun h => ⟨fun hd => h.1 hd.symm, h.2.2, h.2.1⟩⟩
  | eq => exact ⟨Eq.symm, Eq.symm⟩
  | tpp | ntpp | tppi | ntppi => rfl

/-- The box for the converse label quantifies over predecessors for the original label in
any chosen family of regions. -/
theorem satisfies_converse_box_iff {W : Set (Region X)} (v : W → Atom → Prop)
    (r : Rel) (s : W) (φ : Formula Atom) :
    Logic.Modal.Satisfies (model W v) s (Logic.HasDynamicBox.dynBox r.converse φ) ↔
      ∀ t : W, r.Holds t.val s.val → Logic.Modal.Satisfies (model W v) t φ := by
  simp only [satisfies_box_iff, Rel.holds_converse_iff]

end Cslib.Modal.RCC8
