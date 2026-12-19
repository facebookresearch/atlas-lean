/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.PartitionCategory

open PartitionDiagram

-- Vertically stacking two identity strings connects the surviving endpoints.
example : compose identityString identityString (.inl 0) (.inr 0) :=
  compose_through 0 0 0 trivial trivial

-- Horizontally adjacent strings do not join each other.
example : ¬ tensor identityString identityString (.inl 0) (.inr 1) := by
  change ¬ Sum.inl _ = Sum.inr _
  intro h
  cases h

-- Stack a cup and a cap next to two straight strings. Middle points 0 and 1 form the
-- closed loop; middle points 2 and 3 carry strings 0 and 1 respectively.
private def middleLabel (i : Fin 4) : ℕ := if i.val < 2 then 2 else i.val - 2

private abbrev cupWithStrings : Diagram 2 4 := Setoid.ker (Sum.elim Fin.val middleLabel)
private abbrev capWithStrings : Diagram 4 2 := Setoid.ker (Sum.elim middleLabel Fin.val)

example : cupWithStrings (.inr 0) (.inr 1) ∧ capWithStrings (.inl 0) (.inl 1) := ⟨rfl, rfl⟩

example : compose capWithStrings cupWithStrings (.inl 0) (.inr 0) ∧
    compose capWithStrings cupWithStrings (.inl 1) (.inr 1) :=
  ⟨compose_through 0 2 0 rfl rfl, compose_through 1 3 1 rfl rfl⟩

-- Every edge before gluing preserves its label, so connectivity cannot join the two strings.
example : ¬ compose capWithStrings cupWithStrings (.inl 0) (.inr 1) := by
  let u : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ (Fin 4 ⊕ Fin 2) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let v : Fin 4 ⊕ Fin 2 → Fin 2 ⊕ (Fin 4 ⊕ Fin 2) := Sum.inr
  let labels : Setoid (Fin 2 ⊕ (Fin 4 ⊕ Fin 2)) :=
    Setoid.ker (Sum.elim Fin.val (Sum.elim middleLabel Fin.val))
  have hu : cupWithStrings.map u ≤ labels := by
    apply Setoid.gc_map_comap.le_iff_le.mpr
    intro a b h
    cases a <;> cases b <;> exact h
  have hv : capWithStrings.map v ≤ labels := by
    apply Setoid.gc_map_comap.le_iff_le.mpr
    intro a b h
    cases a <;> cases b <;> exact h
  intro h
  have hconn : (cupWithStrings.map u ⊔ capWithStrings.map v) (u (.inl 0)) (v (.inr 1)) := h
  exact Nat.zero_ne_one ((sup_le hu hv) hconn)

-- The family of all partitions satisfies the defining closure conditions.
example : IsPartitionCategory (fun k l ↦ (Set.univ : Set (Diagram k l))) := by
  constructor <;> intros <;> trivial
