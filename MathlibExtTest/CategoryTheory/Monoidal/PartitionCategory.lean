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

-- Capping a pair removes an entirely internal block. There is only one diagram on no points.
example : compose (reflect pair) pair = (⊥ : Diagram 0 0) := by
  ext a
  exact a.elim Fin.elim0 Fin.elim0

-- The family of all partitions satisfies the defining closure conditions.
example : IsPartitionCategory (fun k l ↦ (Set.univ : Set (Diagram k l))) := by
  constructor <;> intros <;> trivial
