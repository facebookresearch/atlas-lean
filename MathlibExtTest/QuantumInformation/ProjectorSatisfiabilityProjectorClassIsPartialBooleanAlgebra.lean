/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra

/-!
# Tests for projector algebras as partial Boolean algebras

Both cases of `projectorClass_isPartialBooleanAlgebra` on the two-dimensional complex Hilbert
space: the finite-dimensional class and the general class each contain the projector algebra of
`EuclideanSpace ℂ (Fin 2)`, which is a partial Boolean algebra.
-/

@[expose] public section

namespace MathlibExtTest.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra

open MathlibExt.QuantumInformation.PartialBooleanAlgebra
open MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra

theorem test_findim_mem :
    (⟨_, projectorStructure ℂ (EuclideanSpace ℂ (Fin 2))⟩ :
      Σ A : Type, PartialBooleanStructure A) ∈ projectorClassFinDim ℂ :=
  ⟨2, by decide, rfl⟩
theorem test_class_mem :
    (⟨_, projectorStructure ℂ (EuclideanSpace ℂ (Fin 2))⟩ :
      Σ A : Type, PartialBooleanStructure A) ∈ projectorClass ℂ :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, rfl⟩
theorem test_findim_isPBA :
    (projectorStructure ℂ (EuclideanSpace ℂ (Fin 2))).IsPartialBooleanAlgebra :=
  (projectorClass_isPartialBooleanAlgebra.{0} ℂ).1 _ test_findim_mem
theorem test_class_isPBA :
    (projectorStructure ℂ (EuclideanSpace ℂ (Fin 2))).IsPartialBooleanAlgebra :=
  (projectorClass_isPartialBooleanAlgebra.{0} ℂ).2 _ test_class_mem

end MathlibExtTest.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra
