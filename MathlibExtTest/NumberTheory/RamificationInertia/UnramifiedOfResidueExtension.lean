/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.RamificationInertia.UnramifiedOfResidueExtension

/-!
# Tests for finite unramified extensions with a prescribed residue field
-/

open IntermediateField

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {K Ω : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  [IsSepClosed Ω]

/-- The residue field of `A` itself is realized, for example by a finite unramified subfield. -/
example : ∃ E : IntermediateField K Ω, IsFiniteUnramified A E := by
  obtain ⟨E, hE, -⟩ :=
    exists_isFiniteUnramified_residueField_algEquiv (K := K) (Ω := Ω) (A := A)
      (IsLocalRing.ResidueField A)
  exact ⟨E, hE⟩

/-- A finite separable residue extension is realized inside the maximal unramified
subextension. -/
example (k : Type u) [Field k] [Algebra (IsLocalRing.ResidueField A) k]
    [FiniteDimensional (IsLocalRing.ResidueField A) k]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) k] :
    ∃ E : IntermediateField K Ω, E ≤ maximalUnramifiedSubextension A K Ω ∧
      ∃ (_ : IsDiscreteValuationRing (integralClosure A E))
        (_ : IsLocalHom (algebraMap A (integralClosure A E))),
        Nonempty (IsLocalRing.ResidueField (integralClosure A E) ≃ₐ[IsLocalRing.ResidueField A]
          k) := by
  obtain ⟨E, hE, hD, hL, he⟩ :=
    exists_isFiniteUnramified_residueField_algEquiv (K := K) (Ω := Ω) (A := A) k
  exact ⟨E, le_maximalUnramifiedSubextension hE, hD, hL, he⟩

/-- An étale extension is realized as an integral closure. -/
example (W : Type*) [CommRing W] [IsDomain W] [IsIntegrallyClosed W] [Algebra A W]
    [Module.Finite A W] [FaithfulSMul A W] [Algebra.Etale A W] :
    ∃ E : IntermediateField K Ω, IsFiniteUnramified A E ∧
      Nonempty (integralClosure A E ≃ₐ[A] W) :=
  exists_isFiniteUnramified_integralClosure_algEquiv_of_etale W
