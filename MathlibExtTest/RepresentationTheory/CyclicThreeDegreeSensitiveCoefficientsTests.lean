/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicThreeCoefficientCohomology
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ThreeNormRankOneNaturality
import MathlibExt.RepresentationTheory.GroupCohomology.LiftedCoefficientComponents

/-!
# Degree-sensitive noninvertible coefficient controls

The coefficient objects are the actual ℤ/3 and ℤ/9 modules. H1 and H2 are
formed from their native cocycle projections before any rank-one reading.
The target unit reads are concrete coefficient cokernel classes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open groupCohomology groupCohomology.CyclicThree

namespace CyclicThreeDegreeSensitiveCoefficientsTests

-- The original noninvertible inclusion has a nonzero actual H1 image.
example : map (MonoidHom.id Group) inclusionRep 1 unitH1Three ≠ 0 := by
  rw [inclusion_H1_unit]
  exact tripleH1Nine_ne_zero

-- The same reduction has a different behavior in degree one.
example : map (MonoidHom.id Group) reductionRep 1 = 0 := reduction_H1_zero

-- Degree two retains the independently formed carry class.
example :
    map (MonoidHom.id Group) reductionRep 2 (cyclicCarryClass (k := ℤ) 3 (1 : ZMod 9)) ≠ 0 := by
  rw [reduction_H2_carry]
  exact carry_H2_three_ne_zero

example : ¬ Function.Injective reduction.hom := reduction_not_injective

private def unitCoefficientNine : (ModuleCat.liftedRankOneHomFunctor ℤ).obj CoefficientNine :=
  (ModuleCat.liftedRankOneHomLinearEquiv ℤ CoefficientNine).symm (ULift.up (1 : ZMod 9))

-- A true coefficient square, using reduction in both rows, is read at the unit.
example :
    ((((ModuleCat.liftedRankOneCokernelChart ℤ (threeCoefficientMap CoefficientThree)).hom).hom
      ((cokernel.map
        ((ModuleCat.liftedRankOneHomFunctor ℤ).map (threeCoefficientMap CoefficientNine))
        ((ModuleCat.liftedRankOneHomFunctor ℤ).map (threeCoefficientMap CoefficientThree))
        ((ModuleCat.liftedRankOneHomFunctor ℤ).map reduction)
        ((ModuleCat.liftedRankOneHomFunctor ℤ).map reduction)
        (by rw [← Functor.map_comp, threeCoefficientMap_square, Functor.map_comp])).hom
          ((cokernel.π ((ModuleCat.liftedRankOneHomFunctor ℤ).map
            (threeCoefficientMap CoefficientNine))).hom unitCoefficientNine))).hom
              (ULift.up (1 : ℤ))).down =
      (ModuleCat.cokernelCocone (threeCoefficientMap CoefficientThree)).π.hom (1 : ZMod 3) := by
  simpa only [unitCoefficientNine, ModuleCat.liftedRankOneHomLinearEquiv_symm_apply,
    one_smul, reduction_intCast, Int.cast_one] using
      ModuleCat.liftedRankOneCokernelChart_naturality_π_unit ℤ
        (threeCoefficientMap CoefficientNine) (threeCoefficientMap CoefficientThree)
        reduction reduction (threeCoefficientMap_square reduction) unitCoefficientNine

-- The native degree-one projection square is reused rather than replaced by an input chart.
example :
    ((((ModuleCat.liftedRankOneHomFunctor ℤ).map
      (map (MonoidHom.id Group) inclusionRep 1)).hom
      ((ModuleCat.liftedRankOneHomLinearEquiv ℤ (H1 AThree)).symm
        (ULift.up unitH1Three))).hom (ULift.up (1 : ℤ))).down = tripleH1Nine := by
  simpa only [unitH1Three, inclusion_unitCocycle, tripleH1Nine] using
    liftedRankOne_H1π_coefficient_unit (MonoidHom.id Group) inclusionRep unitCocycleThree

-- The H2 reduction is proved first; its transported norm reads the nonzero concrete unit.
example :
    ((((ModuleCat.liftedRankOneCokernelChart ℤ (threeCoefficientMap CoefficientThree)).hom).hom
      ((threeNormH2RankOne CoefficientThree generator generator_cube).hom
        (map (MonoidHom.id Group) reductionRep 2
          (cyclicCarryClass (k := ℤ) 3 (1 : ZMod 9))))).hom (ULift.up (1 : ℤ))).down =
      (ModuleCat.cokernelCocone (threeCoefficientMap CoefficientThree)).π.hom (1 : ZMod 3) := by
  rw [reduction_H2_carry]
  simpa only [cyclicCarryClass, carry_three_norm] using
    threeNormH2RankOne_π_unit CoefficientThree generator generator_cube
      (cyclicCarryCocycle (k := ℤ) 3 (1 : ZMod 3))

-- The coefficient reader is independently checked for nonzeroness.
example :
    (ModuleCat.cokernelCocone (threeCoefficientMap CoefficientThree)).π.hom
      (1 : ZMod 3) ≠ 0 := threeQuotient_unit_ne_zero

end CyclicThreeDegreeSensitiveCoefficientsTests
