/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LeftInvariantMean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Fintype.Perm

open BoundedContinuousFunction MetaMathlibExt WithTopology
open scoped BigOperators

namespace MathlibExtTest

private noncomputable def average {G : Type*} [Fintype G] :
    (WithDiscreteTopology G →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x : G, f (toTopology _ x)) / Fintype.card G
  map_add' f h := by simp [Finset.sum_add_distrib, add_div]
  map_smul' r f := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum, mul_div_assoc]

-- Build a mean from finite sums, independently of the inversion theorem. The reindexing
-- is by inverse *left* multiplication, including when the group is not commutative.
private noncomputable def finiteMean (G : Type*) [Group G] [Fintype G] : LeftInvariantMean G :=
  LeftInvariantMean.mk
    (PositiveLinearMap.mk₀ average fun f (hf : ∀ x, 0 ≤ f x) ↦
      div_nonneg (Finset.sum_nonneg fun x _ ↦ hf (toTopology _ x)) (Nat.cast_nonneg _))
    (by
      change average 1 = 1
      simp [average, Fintype.card_ne_zero])
    (fun g f ↦ by
      change (∑ x : G, f (toTopology _ (g⁻¹ * x))) / Fintype.card G = _
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x ↦ f (toTopology _ x)))

-- The trivial-group average of a constant is just that constant, even for a negative constant.
example : (finiteMean PUnit).toPositiveLinearMap (const _ (-3)) = -3 := by
  change average (const _ (-3)) = -3
  simp [average]

-- The general construction applies to the nonabelian symmetric group on three letters.
example : Nonempty (LeftInvariantMean (Equiv.Perm (Fin 3))) :=
  ⟨finiteMean _⟩

-- Client: transport the finite mean to the right-translation convention.
example : ∃ m : (WithDiscreteTopology (Equiv.Perm (Fin 3)) →ᵇ ℝ) →ₚ[ℝ] ℝ,
    m 1 = 1 ∧
      ∀ (g : Equiv.Perm (Fin 3)) (f : WithDiscreteTopology (Equiv.Perm (Fin 3)) →ᵇ ℝ),
        m (f.compContinuous
          ⟨fun x ↦ toTopology _ (ofTopology x * g), continuous_of_discreteTopology⟩) = m f :=
  (nonempty_leftInvariantMean_iff _).mp ⟨finiteMean _⟩

end MathlibExtTest
