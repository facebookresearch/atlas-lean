/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.PositiveTailKernel
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Native cone boundaries of the two cyclic short exact sequences

The native homology-sequence boundary of a mapping-cone triangle agrees
with the connecting map of its short exact sequence through the actual
cone-to-quotient quasi-isomorphism. Here this theorem is applied separately
to the first/S SBI sequence and to the positive-tail localization sequence.
Their kernels and degree shifts are retained. Naturality uses morphisms
of the actual short complexes, hence actual chain-map commuting squares.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NativeBoundary

variable {R : Type u} [CommRing R] {G H : GradedMixed R}
  (M : ∀ q : ℤ, NegativeCyclicModel G q) (N : ∀ q : ℤ, NegativeCyclicModel H q)

/-- The actual SBI cone boundary is the native B of the earned first/S short exact sequence. -/
theorem sbi_boundary (p n : ℤ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (SBI.sequence M p).f) n (n + 1) rfl =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _ ≫
      homologyMap (CochainComplex.mappingCone.descShortComplex (SBI.sequence M p)) n ≫
        SBI.B M p n ≫
          (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) (n + 1)).inv.app _ :=
  CochainComplex.mappingCone.homologySequenceδ_triangleh (SBI.sequence_shortExact M p)
    n (n + 1) rfl

/-- The actual positive-tail cone boundary is the connecting map of NC(p+1)[-2] → P(p) → CY(p). -/
theorem localization_boundary (p n : ℤ) :
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (PositiveTailKernel.sequence M p).f) n (n + 1) rfl =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _ ≫
      homologyMap (CochainComplex.mappingCone.descShortComplex (PositiveTailKernel.sequence M p)) n ≫
        PositiveTailKernel.boundary M p n ≫
          (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) (n + 1)).inv.app _ :=
  CochainComplex.mappingCone.homologySequenceδ_triangleh (PositiveTailKernel.sequence_shortExact M p)
    n (n + 1) rfl

/-- Actual commuting SBI chain maps give naturality of native B, with both original degree shifts. -/
@[reassoc]
theorem sbi_naturality (p n : ℤ) (f : SBI.sequence M p ⟶ SBI.sequence N p) :
    SBI.B M p n ≫ homologyMap f.τ₁ (n + 1) = homologyMap f.τ₃ n ≫ SBI.B N p n :=
  HomologicalComplex.HomologySequence.δ_naturality f
    (SBI.sequence_shortExact M p) (SBI.sequence_shortExact N p) n (n + 1) rfl

/-- Actual commuting localization chain maps give naturality of the positive-tail connecting map. -/
@[reassoc]
theorem localization_naturality (p n : ℤ)
    (f : PositiveTailKernel.sequence M p ⟶ PositiveTailKernel.sequence N p) :
    PositiveTailKernel.boundary M p n ≫ homologyMap f.τ₁ (n + 1) =
      homologyMap f.τ₃ n ≫ PositiveTailKernel.boundary N p n :=
  HomologicalComplex.HomologySequence.δ_naturality f
    (PositiveTailKernel.sequence_shortExact M p) (PositiveTailKernel.sequence_shortExact N p)
    n (n + 1) rfl

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NativeBoundary
