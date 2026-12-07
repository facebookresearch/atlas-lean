/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneCoefficientNaturality
import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CompletionMilnor
import MathlibExtTest.Algebra.Homology.NegativeTensorCompletionClients

/-!
# Coefficient coherence on the actual preceding homology tower

The tower is H⁻¹ of the actual finite columns of the characteristic-two
polynomial mixed model. Its map is induced by T↦T²+T. The coefficient
functor is tensoring with ℤ², and its nonidentity transformation is the
written shear. The clients exercise the existing lim¹ comparison on this
actual tower and the new functor/coefficient squares, without asserting
that the preceding lim¹ vanishes or that homology bonding is split.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.FiniteProjectivePrecedingLimOne

abbrev original := NegativeTensorCompletion.original
abbrev U := NegativeTensorCompletion.U
abbrev F := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev A := CompletionMilnor.precedingTower original 0
abbrev α := (ModuleCat.tensorBifunctorAt ℤ).map NegativeTensorCompletion.shear

def towerMap : A ⟶ A :=
  sequentialHomologyTowerMap
    (ColumnTower.map original original
      (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
      (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient))
    (-1)

/-- The native left endpoint remains the concrete cokernel of the signed
preceding-homology tower difference. -/
def coefficientIso : F.obj (sequentialLimOne A) ≅ sequentialLimOne (A ⋙ F) :=
  (sequentialLimOneCoefficientNatIso F).app A

theorem coefficientIso_quotient :
    F.map (sequentialLimOneπ A) ≫ coefficientIso.hom =
      piComparison F (fun n : ℕ => A.obj (Opposite.op n)) ≫ sequentialLimOneπ (A ⋙ F) :=
  map_sequentialLimOneπ_comp_comparison F A

theorem actual_tower_square :
    F.map (sequentialLimOneMap towerMap) ≫ coefficientIso.hom =
      coefficientIso.hom ≫ sequentialLimOneMap (Functor.whiskerRight towerMap F) :=
  sequentialLimOneComparison_naturality F towerMap

theorem actual_coefficient_square :
    α.app (sequentialLimOne A) ≫ coefficientIso.hom =
      coefficientIso.hom ≫ sequentialLimOneMap (Functor.whiskerLeft A α) :=
  sequentialLimOneComparison_transformation F α A

theorem actual_inverse_square :
    coefficientIso.inv ≫ α.app (sequentialLimOne A) =
      sequentialLimOneMap (Functor.whiskerLeft A α) ≫ coefficientIso.inv :=
  sequentialLimOneCoefficient_inverse_transformation F α A

/-- The genuine preceding endpoint of the actual Milnor sequence is
transported by the existing coefficient comparison, without a zero-endpoint premise. -/
example : IsIso (sequentialLimOneComparison F A) := inferInstance

example : F.map (sequentialLimOneπ A) ≫ coefficientIso.hom =
    piComparison F (fun n : ℕ => A.obj (Opposite.op n)) ≫ sequentialLimOneπ (A ⋙ F) :=
  coefficientIso_quotient

example : F.map (sequentialLimOneMap towerMap) ≫ coefficientIso.hom =
    coefficientIso.hom ≫ sequentialLimOneMap (Functor.whiskerRight towerMap F) := actual_tower_square

example : α.app (sequentialLimOne A) ≫ coefficientIso.hom =
    coefficientIso.hom ≫ sequentialLimOneMap (Functor.whiskerLeft A α) := actual_coefficient_square

example : coefficientIso.inv ≫ α.app (sequentialLimOne A) =
    sequentialLimOneMap (Functor.whiskerLeft A α) ≫ coefficientIso.inv := actual_inverse_square

end MathlibExtTest.FiniteProjectivePrecedingLimOne
