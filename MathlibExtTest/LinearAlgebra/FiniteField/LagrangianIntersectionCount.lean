/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.LagrangianIntersectionCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace LinearMap.BilinForm

open Module

private noncomputable abbrev count {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (X : Submodule K V) (k : ℕ) :=
  Nat.card {L : Submodule K V // B.IsLagrangian L ∧ finrank K (L ⊓ X : Submodule K V) = k}

section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (ha : B.IsAlt) (hN : B.Nondegenerate)
    (X : Submodule (ZMod 2) V) (hX : B.IsLagrangian X)

include ha hN hX

private theorem binary (n k : ℕ) (hd : finrank (ZMod 2) V = 2 * n) (hk : k ≤ n) :
    count B X k = MathlibExt.gaussBinom 2 n k * 2 ^ (n - k + 1).choose 2 := by
  have h := natCard_lagrangian_intersection (ZMod 2) V B ha hN X hX n k hd hk
  rwa [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h

-- In dimension four the fibers have sizes 8, 6, 1 and sum to (2+1)(2²+1).
example (hd : finrank (ZMod 2) V = 4) :
    count B X 0 = 8 ∧ count B X 1 = 6 ∧ count B X 2 = 1 ∧
      (∑ k ∈ Finset.range 3, count B X k) = ∏ j ∈ Finset.range 2, (2 ^ (j + 1) + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [binary B ha hN X hX 2 0 hd (by decide), binary B ha hN X hX 2 1 hd (by decide),
    binary B ha hN X hX 2 2 hd (by decide)]
  decide

example (hd : finrank (ZMod 2) V = 0) : count B X 0 = 1 :=
  binary B ha hN X hX 0 0 hd (by decide)
end

-- In a symplectic plane all lines are isotropic: a fixed line has q transverse lines.
example {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hN : B.Nondegenerate) (X : Submodule K V)
    (hX : B.IsLagrangian X) (hd : finrank K V = 2) : count B X 0 = Nat.card K := by
  simpa [count] using natCard_lagrangian_intersection K V B ha hN X hX 1 0 hd (by decide)

end LinearMap.BilinForm
