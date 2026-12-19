/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegerParameterCyclicCubic
import Mathlib.RingTheory.AdjoinRoot

open Polynomial IntermediateField
open scoped IntermediateField

#print axioms IntermediateField.integer_parameter_cyclic_cubic_splitting_fields
#print axioms IntermediateField.integer_parameter_cyclic_cubic_irreducible
#print axioms IntermediateField.integer_parameter_cyclic_cubic_discr

-- Irreducibility is available before any root field is built, so it can supply the `Fact`
-- that makes `AdjoinRoot` a field. Adjoining that root gives a cyclic cubic splitting field.
private noncomputable abbrev cubic (k : ℤ) : ℚ[X] :=
  X^3-C ((k^2+k+7 : ℤ) : ℚ)*X+C ((k^2+k+7 : ℤ) : ℚ)

private instance (k : ℤ) : Fact (Irreducible (cubic k)) :=
  ⟨integer_parameter_cyclic_cubic_irreducible k⟩

private instance (k : ℤ) : CharZero (AdjoinRoot (cubic k)) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot (cubic k))).injective

example (k : ℤ) :
    (cubic k).IsSplittingField ℚ ℚ⟮AdjoinRoot.root (cubic k)⟯ ∧
      Nat.card (ℚ⟮AdjoinRoot.root (cubic k)⟯ ≃ₐ[ℚ] ℚ⟮AdjoinRoot.root (cubic k)⟯) = 3 ∧
      IsCyclic (ℚ⟮AdjoinRoot.root (cubic k)⟯ ≃ₐ[ℚ] ℚ⟮AdjoinRoot.root (cubic k)⟯) := by
  have h := integer_parameter_cyclic_cubic_splitting_fields k (AdjoinRoot.root (cubic k))
    (by
      change aeval _ (cubic k) = 0
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ _) (AdjoinRoot.of (cubic k))]
      exact AdjoinRoot.eval₂_root _)
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

-- The discriminant at `k = 0` (where `a = 7`) and at `k = -2` (where `a = 9`).
example : (⟨1, 0, -7, 7⟩ : Cubic ℚ).discr = 49 := by
  have h := (integer_parameter_cyclic_cubic_discr 0).2
  norm_num at h; exact h

example : (⟨1, 0, -9, 9⟩ : Cubic ℚ).discr = 729 := by
  have h := (integer_parameter_cyclic_cubic_discr (-2)).2
  norm_num at h; exact h
