/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CollapseContractible

open Topology

universe u

/-- The relation identifying all points of `A` and nothing else. -/
private def collapseSetoid {X : Type u} (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun
        | Or.inl h => Or.inl h.symm
        | Or.inr h => Or.inr ⟨h.2, h.1⟩
      trans := fun
        | Or.inl rfl, h => h
        | Or.inr h, Or.inl rfl => Or.inr h
        | Or.inr h, Or.inr h' => Or.inr ⟨h.1, h'.2⟩ }

-- The quotient type by the collapsing relation satisfies the kernel hypothesis, so `X` is
-- homotopy equivalent to `X/A` built as a `Quotient`.
example {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : A.HasHomotopyExtensionProperty.{u, u}) [ContractibleSpace A] :
    Nonempty (ContinuousMap.HomotopyEquiv X (Quotient (collapseSetoid A))) := by
  let q : C(X, Quotient (collapseSetoid A)) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  obtain ⟨e, -⟩ := hA.exists_homotopyEquiv_of_isQuotientMap q isQuotientMap_quotient_mk'
    (fun x y => Quotient.eq (r := collapseSetoid A))
  exact ⟨e⟩
