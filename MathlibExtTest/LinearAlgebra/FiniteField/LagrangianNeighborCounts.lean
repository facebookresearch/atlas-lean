/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.LagrangianNeighborCounts

namespace LinearMap.BilinForm.SymplecticNeighborTests

open Module

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private abbrev adj (B : LinearMap.BilinForm K V) (D : ℕ) (W Z : Submodule K V) :=
  B.IsLagrangian Z ∧ finrank K (W ⊓ Z : Submodule K V) + 1 = D

-- Adjacent binary Lagrangians in dimension six: one closer, one equally far, twelve farther.
example (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hn : B.Nondegenerate) (U W : Submodule K V)
    (hU : B.IsLagrangian U) (hW : B.IsLagrangian W) (hq : Nat.card K = 2) (hd : finrank K V = 6)
    (hi : finrank K (U ⊓ W : Submodule K V) = 2) :
    Nat.card {Z // adj B 3 W Z ∧ finrank K (U ⊓ Z : Submodule K V) = 3} = 1 ∧
    Nat.card {Z // adj B 3 W Z ∧ finrank K (U ⊓ Z : Submodule K V) = 2} = 1 ∧
    Nat.card {Z // adj B 3 W Z ∧ finrank K (U ⊓ Z : Submodule K V) + 1 = 2} = 12 := by
  obtain ⟨x, y, z, _⟩ :=
    natCard_lagrangian_neighbors_by_intersection K V (D := 3) hd B ha hn U W hU hW
  rw [hi, hq] at x y z
  exact ⟨x.trans (by decide), y.trans (by decide), z.trans (by decide)⟩

-- Disjoint Lagrangians: a neighbor cannot lower the intersection below zero.
example (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hn : B.Nondegenerate) (U W : Submodule K V)
    (hU : B.IsLagrangian U) (hW : B.IsLagrangian W) (hq : Nat.card K = 3) (hd : finrank K V = 4)
    (hi : finrank K (U ⊓ W : Submodule K V) = 0) :
    Nat.card {Z // adj B 2 W Z ∧ finrank K (U ⊓ Z : Submodule K V) = 1} = 4 ∧
    Nat.card {Z // adj B 2 W Z ∧ finrank K (U ⊓ Z : Submodule K V) = 0} = 8 ∧
    Nat.card {Z // adj B 2 W Z ∧ finrank K (U ⊓ Z : Submodule K V) + 1 = 0} = 0 := by
  obtain ⟨x, y, z, _⟩ :=
    natCard_lagrangian_neighbors_by_intersection K V (D := 2) hd B ha hn U W hU hW
  rw [hi, hq] at x y z
  exact ⟨x.trans (by decide), y.trans (by decide), z.trans (by decide)⟩

end LinearMap.BilinForm.SymplecticNeighborTests
