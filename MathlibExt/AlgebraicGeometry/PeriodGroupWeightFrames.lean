/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels
public import MathlibExt.LinearAlgebra.LocalizedLatticeStandard

/-!
# Weight frames of the standard period lattice

The filtration parameter of a marked untilting is a nonzerodivisor of `B_dR⁺`, so the standard
integral module `(B_dR⁺)ⁿ` is a period lattice (`standardPeriodLattice`, from
`LocalizedLattices.standardLattice`). For a weight splitting of a representation, the columns of
its basis matrix, carried to `B_dR⁺` by the scalar lift, form a basis of that lattice
(`weightBasis`), which gives the requested weight frame (`weightFrame`).

Source: Fargues--Scholze, arXiv:2102.13459v4, Sections VI.1--VI.2, as cited in
`MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

open _root_.CategoryTheory _root_.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open AffinoidPeriodRings AlgebraicGroupPointRepresentations
open MathlibExt.LinearAlgebra.LocalizedLattices

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
  (G : Over (Spec (.of E.field))) [GrpObj G]

/-- **The standard period lattice.** For a marked untilting with filtration parameter $\xi$, the
standard module $(B_{dR}^+)^n \subseteq B_{dR}^+[1/\xi]^n$ as a period lattice; it is a lattice
because $\xi$ is a nonzerodivisor. -/
def standardPeriodLattice (n : ℕ) : PeriodLattice p C T L x n :=
  standardLattice n (algebraMap_injective_of_isRegular _ x.regular)

/-- **The basis of a weight splitting in the standard period lattice.** For a weight splitting
$W$ of a representation, the basis of the standard period lattice whose $i$-th vector has
coordinates the $i$-th column of the basis matrix of $W$, carried to $B_{dR}^+$ by the scalar
lift. -/
def weightBasis {n : ℕ} {ρ : Representation E.field G n} {μ : Cocharacter E.field G}
    (W : WeightSplitting E.field G n ρ μ) :
    Module.Basis (Fin n) (DeRhamPlus p T.affine.pair)
      (standardPeriodLattice p C T L x n).module :=
  ((Pi.basisFun (DeRhamPlus p T.affine.pair) (Fin n)).map
      (LinearMap.GeneralLinearGroup.toLinearEquiv
        (Matrix.GeneralLinearGroup.toLin
          (Matrix.GeneralLinearGroup.map L.map W.basis)))).map
    (standardEquiv n (algebraMap_injective_of_isRegular _ x.regular))

/-- **Columns of the weight basis.** The $j$-th coordinate of the $i$-th vector of the weight
basis is the image in $B_{dR}^+[1/\xi]$ of the $(j, i)$ entry of the basis matrix of $W$. -/
theorem weightBasis_apply {n : ℕ} {ρ : Representation E.field G n} {μ : Cocharacter E.field G}
    (W : WeightSplitting E.field G n ρ μ) (i j : Fin n) :
    (weightBasis p C T L x G W i).val j = algebraMap (DeRhamPlus p T.affine.pair)
      (FractionRing (DeRhamPlus p T.affine.pair) x.value) (L.map (W.basis j i)) := by
  have hv : (LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map L.map W.basis))) (Pi.single i 1) =
        Matrix.mulVec ((Matrix.GeneralLinearGroup.map L.map W.basis : GL (Fin n) _) :
          Matrix (Fin n) (Fin n) _) (Pi.single i 1) :=
    rfl
  change standardMap _ _ n ((LinearMap.GeneralLinearGroup.toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map L.map W.basis)))
      (Pi.basisFun _ (Fin n) i)) j = _
  rw [Pi.basisFun_apply, hv, Matrix.mulVec_single_one]
  rfl

end MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

namespace WantedExt.AlgebraicGeometry.PeriodGroupPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicGroupPointRepresentations
open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.PeriodGroupPositionModels

/-- Native scalar extension fixes every source basis column in the standard integral lattice. -/
def weightFrame (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
    {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T) (x : Parameter p C T L)
    (G : Over (Spec (.of E.field))) [GrpObj G] (n : ℕ) (ρ : Representation E.field G n)
    (μ : Cocharacter E.field G) (W : WeightSplitting E.field G n ρ μ) :
    WeightFrame p C T L x G W where
  lattice := standardPeriodLattice p C T L x n
  normalized := rfl
  basis := weightBasis p C T L x G W
  columns := weightBasis_apply p C T L x G W

end WantedExt.AlgebraicGeometry.PeriodGroupPositions
