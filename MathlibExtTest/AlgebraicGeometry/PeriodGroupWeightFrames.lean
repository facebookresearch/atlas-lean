/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PeriodGroupWeightFrames

/-! Tests for the standard lattice and `weightFrame`. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.LinearAlgebra.LocalizedLattices
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels
open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open WantedExt.AlgebraicGeometry.PeriodGroupPositions

noncomputable section

/-- Over `ℤ` with `r = 2`, the standard module `ℤ³ ⊆ ℤ[1/2]³` is a lattice. -/
example : Lattice ℤ 2 3 :=
  standardLattice 3 (algebraMap_injective_of_isRegular ℤ (r := 2)
    (isRegular_iff_ne_zero.mpr (by norm_num)))

/-- Its module is the standard module and it is bounded by `0`. -/
example (h : Function.Injective (algebraMap ℤ (FractionRing ℤ (2 : ℤ)))) :
    (standardLattice 3 h).module = standard ℤ 2 3 ∧ IsBoundedBy ℤ 2 3 (standardLattice 3 h) 0 :=
  ⟨rfl, by simp [IsBoundedBy, standardLattice]⟩

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

/-- Every weight splitting has its weight frame on the standard period lattice. -/
example (n : ℕ) (ρ : Representation E.field G n) (μ : Cocharacter E.field G)
    (W : WeightSplitting E.field G n ρ μ) : WeightFrame p C T L x G W :=
  weightFrame p C T L x G n ρ μ W

/-- The frame's basis vectors have the basis columns of the splitting as coordinates. -/
example (n : ℕ) (ρ : Representation E.field G n) (μ : Cocharacter E.field G)
    (W : WeightSplitting E.field G n ρ μ) (i j : Fin n) :
    ((weightFrame p C T L x G n ρ μ W).basis i).val j =
      algebraMap (DeRhamPlus p T.affine.pair) (FractionRing (DeRhamPlus p T.affine.pair) x.value)
        (L.map (W.basis j i)) :=
  (weightFrame p C T L x G n ρ μ W).columns i j

end
