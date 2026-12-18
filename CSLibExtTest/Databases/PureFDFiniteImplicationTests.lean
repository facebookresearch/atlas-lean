/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencies

/-! # Finite versus unrestricted implication for pure FDs -/

namespace Cslib.Databases.PureFDFiniteImplicationTests

example {S : RelationalSchema} {V : Type*} (F : Set (Dependency S))
    (R : S.Name) (f : FD (S.Attr R))
    (hF : ∀ d ∈ F, ∃ Q : S.Name, ∃ g : FD (S.Attr Q), d = .functional Q g) :
    Dependency.FinitelyImplies V F (.functional R f) ↔
      Dependency.Implies V F (.functional R f) :=
  Dependency.finitelyImplies_iff_implies_functional F R f hF

private def schema : RelationalSchema.{0, 0} where
  Name := Unit
  Attr _ := Bool

private def fd : FD Bool := ⟨{false}, {true}⟩

-- The two rows agree at false but disagree at true, even over the finite Boolean value type.
example : ¬ Dependency.FinitelyImplies Bool (∅ : Set (Dependency schema))
    (.functional () fd) := by
  intro h
  let z : Bool → Bool := fun _ => false
  let w : Bool → Bool := id
  let I : schema.Instance Bool := fun _ => {z, w}
  have pureFD : ∀ d ∈ (∅ : Set (Dependency schema)),
      ∃ Q : schema.Name, ∃ g : FD (schema.Attr Q), d = .functional Q g := by
    intro d hd
    exact (Set.notMem_empty d hd).elim
  have hh := (Dependency.finitelyImplies_iff_implies_functional ∅ () fd pureFD).mp h I
    (fun d hd => (Set.notMem_empty d hd).elim)
  change fd.HoldsIn (I ()) at hh
  have hz : z ∈ I () := by
    change z ∈ ({z, w} : Set (Bool → Bool))
    exact Set.mem_insert_iff.mpr (Or.inl rfl)
  have hw : w ∈ I () := by
    change w ∈ ({z, w} : Set (Bool → Bool))
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton w))
  have hagree : ∀ a ∈ fd.lhs, z a = w a := by
    intro a ha
    change a ∈ ({false} : Finset Bool) at ha
    have hfalse : a = false := Finset.mem_singleton.mp ha
    subst a
    rfl
  have htrue : true ∈ fd.rhs := by
    change true ∈ ({true} : Finset Bool)
    exact Finset.mem_singleton.mpr rfl
  exact Bool.false_ne_true (hh z hz w hw hagree true htrue)

end Cslib.Databases.PureFDFiniteImplicationTests
