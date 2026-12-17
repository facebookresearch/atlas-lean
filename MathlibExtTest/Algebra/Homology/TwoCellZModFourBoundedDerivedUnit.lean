/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.TwoCellZModFourModelUnits
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelExactTargetUnits
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The actual derived unit of the finite modulo-four complex

The original complex $K=(\mathbb Z/4\xrightarrow2\mathbb Z/4)$ extended by
zero is bounded below in degree zero. The canonical existence theorem supplies
an actual bounded below injective complex and a quasi-isomorphism from $K$.
The unit-preserving given-model charts then compute the canonical bounded below
right derived functors of the identity and the exact forgetful functor.

The same augmentation is used throughout. No comparison isomorphism or
right-derived value is an input to the construction.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Functor

namespace HomologicalComplex.TwoCell.ZModFour

instance integerComplex_isStrictlyGE_zero : integerComplex.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  exact integerComplex_zero_term n (by omega) (by omega)

/-- **The actual bounded input.** It is the original two-cell integer
complex, with the termwise lower bound zero earned from its literal support.

Source: derived here.
-/
def boundedInput : CochainComplex.Plus (ModuleCat.{0} R) :=
  ⟨integerComplex, ⟨0, inferInstance⟩⟩

/-- **Canonical bounded injective replacement data.** The canonical resolution
theorem gives an actual injective-object complex and an actual augmentation
which is a quasi-isomorphism. Its lower bound is the original bound zero.

Source: derived here.
-/
lemma existsBoundedInjectiveModel :
    ∃ (J : CochainComplex.Plus (InjectiveObject (ModuleCat.{0} R)))
      (_ : J.obj.IsStrictlyGE 0)
      (u : boundedInput ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj J),
      CochainComplex.Plus.quasiIso (ModuleCat.{0} R) u :=
  CochainComplex.Plus.exists_quasiIso_injective boundedInput 0

/-- **The actual selected bounded injective model.** Choose only from the
canonical existence theorem on the original finite complex.

Source: derived here.
-/
def boundedInjectiveModel : CochainComplex.Plus (InjectiveObject (ModuleCat.{0} R)) :=
  Classical.choose existsBoundedInjectiveModel

instance boundedInjectiveModel_isStrictlyGE_zero : boundedInjectiveModel.obj.IsStrictlyGE 0 :=
  Classical.choose (Classical.choose_spec existsBoundedInjectiveModel)

/-- **The original chosen augmentation.** Its source is the original
finite complex and its target is the canonical injective-object model.

Source: derived here.
-/
def boundedAugmentation : boundedInput ⟶
    (InjectiveObject.ι _).mapCochainComplexPlus.obj boundedInjectiveModel :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec existsBoundedInjectiveModel))

instance boundedAugmentation_quasiIso : QuasiIso boundedAugmentation.hom :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec existsBoundedInjectiveModel))

universe wC wD

variable [HasDerivedCategory.{wC} (ModuleCat.{0} R)]
variable [HasDerivedCategory.{wD} AddCommGrpCat.{0}]

/-- **The computed ordinary derived forgetful value.** The existing
actual-model chart identifies the homology of the same forgotten injective
complex with the homology of canonical $R^+U(K)$.

Source: derived here.
-/
def boundedForgetfulCohomologyIso (n : ℤ) :
    ((forgetful.mapHomologicalComplex (.up ℤ)).obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj boundedInjectiveModel).obj).homology n ≅
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
        (forgetful.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj boundedInput)) :=
  boundedInjectiveModelRightDerivedPlusCohomologyIso forgetful boundedAugmentation n

/-- **The original forgetful augmentation-unit equation.** The homology
map of the actual forgotten augmentation followed by the computed chart is
exactly the canonical bounded below right-derived cohomology unit of $K$.

Source: derived here.
-/
lemma boundedForgetfulCohomologyIso_unit (n : ℤ) :
    homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map boundedAugmentation.hom) n ≫
        (boundedForgetfulCohomologyIso n).hom =
      rightDerivedPlusCohomologyUnit forgetful boundedInput n :=
  boundedInjectiveModelRightDerivedPlusCohomologyIso_unit forgetful boundedAugmentation n

/-- **The actual identity-to-forgetful derived target chart.** Both canonical
right derived functors are computed from the same selected augmentation of
the original finite complex; the intervening target homology chart is canonical.

Source: derived here.
-/
def boundedForgetfulDerivedTargetIso (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
      (forgetful.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj boundedInput)) ≅
      forgetful.obj ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) n).obj
        ((𝟭 (ModuleCat.{0} R)).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj boundedInput))) :=
  boundedModelDerivedExactTargetIso (𝟭 _) forgetful boundedAugmentation n

/-- **The actual derived target chart retains the original unit.** The
forgetful unit on $K$ followed by the chart equals the canonical homology chart
on $K$ followed by the forgotten identity-functor derived unit.

Source: derived here.
-/
lemma boundedForgetfulDerivedTargetIso_unit (n : ℤ) :
    rightDerivedPlusCohomologyUnit forgetful boundedInput n ≫
        (boundedForgetfulDerivedTargetIso n).hom =
      (boundedModelExactTargetHomologyIso (𝟭 _) forgetful boundedInput n).hom ≫
        forgetful.map (rightDerivedPlusCohomologyUnit (𝟭 _) boundedInput n) :=
  boundedModelDerivedExactTargetIso_unit (𝟭 _) forgetful boundedAugmentation n

/-- **The ordinary forgetful derived unit is invertible.** Exact forgetful
transport preserves the actual augmentation's quasi-isomorphism. Its homology
map and the existing given-model chart are both invertible, and their composite
is the actual canonical unit.

Source: derived here.
-/
instance boundedForgetfulUnit_isIso (n : ℤ) :
    IsIso (rightDerivedPlusCohomologyUnit forgetful boundedInput n) := by
  rw [← boundedForgetfulCohomologyIso_unit n]
  infer_instance

/-- **The ordinary homology-to-derived forgetful chart.** This is the actual
canonical unit, now proved invertible from the original augmentation and exact
forgetful transport.

Source: derived here.
-/
def boundedForgetfulOrdinaryIso (n : ℤ) :
    ((forgetful.mapHomologicalComplex (.up ℤ)).obj integerComplex).homology n ≅
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
        (forgetful.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj boundedInput)) :=
  asIso (rightDerivedPlusCohomologyUnit forgetful boundedInput n)

@[simp] lemma boundedForgetfulOrdinaryIso_hom (n : ℤ) :
    (boundedForgetfulOrdinaryIso n).hom = rightDerivedPlusCohomologyUnit forgetful boundedInput n :=
  rfl

/-- **The original finite scalar map in the bounded category.** It is the
same integer extension of the original two-cell scalar action.

Source: derived here.
-/
def boundedAction (r : R) : boundedInput ⟶ boundedInput :=
  ObjectProperty.homMk (integerAction r)

/-- **The canonical derived scalar action.** Apply $R^+U$ to the actual
localized original bounded scalar map, then take its canonical homology map.

Source: derived here.
-/
def boundedDerivedAction (r : R) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
        (forgetful.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj boundedInput)) ⟶
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).obj
        (forgetful.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj boundedInput)) :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{0} n).map
    (forgetful.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (boundedAction r)))

/-- **The actual derived action through the original unit.** Naturality
of the canonical unit expresses this action as conjugation by the original
ordinary-to-derived chart.

Source: derived here.
-/
lemma boundedDerivedAction_unit (r : R) (n : ℤ) :
    homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map (integerAction r)) n ≫
        (boundedForgetfulOrdinaryIso n).hom =
      (boundedForgetfulOrdinaryIso n).hom ≫ boundedDerivedAction r n :=
  actualRightDerivedPlusCohomologyUnit_naturality forgetful (boundedAction r) n

/-- **The original integer scalar-two action after forgetting.** Its
homology action is still zero in the actual integer degrees $0,1$.

Source: derived here.
-/
lemma forgetful_integer_homology_two (i : Fin 2) :
    homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map (integerAction 2))
        (i.val : ℤ) = 0 := by
  apply (cancel_mono (forgetful.mapHomologicalComplexHomologyIso (.up ℤ) (i.val : ℤ)).hom.app
    integerComplex).1
  simpa [integer_homology_two] using
    forgetful.mapHomologicalComplexHomologyIso_hom_naturality (.up ℤ) (i.val : ℤ)
      (integerAction 2)

/-- **The original integer scalar-three action after forgetting.** Its
homology action is still the identity in the actual integer degrees $0,1$.

Source: derived here.
-/
lemma forgetful_integer_homology_three (i : Fin 2) :
    homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map (integerAction 3))
        (i.val : ℤ) = 𝟙 _ := by
  apply (cancel_mono (forgetful.mapHomologicalComplexHomologyIso (.up ℤ) (i.val : ℤ)).hom.app
    integerComplex).1
  simpa [integer_homology_three] using
    forgetful.mapHomologicalComplexHomologyIso_hom_naturality (.up ℤ) (i.val : ℤ)
      (integerAction 3)

/-- **The actual bounded derived scalar-two action is zero.** The original
unit transports the computed scalar-two homology map to canonical $R^+U(K)$.

Source: derived here.
-/
lemma boundedDerivedAction_two (i : Fin 2) : boundedDerivedAction 2 (i.val : ℤ) = 0 := by
  apply (cancel_epi (boundedForgetfulOrdinaryIso (i.val : ℤ)).hom).1
  have h := boundedDerivedAction_unit 2 (i.val : ℤ)
  rw [forgetful_integer_homology_two, zero_comp] at h
  simpa using h.symm

/-- **The actual bounded derived scalar-three action is the identity.**
The original unit transports the computed scalar-three homology action to
canonical $R^+U(K)$.

Source: derived here.
-/
lemma boundedDerivedAction_three (i : Fin 2) : boundedDerivedAction 3 (i.val : ℤ) = 𝟙 _ := by
  apply (cancel_epi (boundedForgetfulOrdinaryIso (i.val : ℤ)).hom).1
  have h := boundedDerivedAction_unit 3 (i.val : ℤ)
  rw [forgetful_integer_homology_three, id_comp] at h
  simpa using h.symm

example : boundedDerivedAction 2 0 = 0 := boundedDerivedAction_two 0
example : boundedDerivedAction 2 1 = 0 := boundedDerivedAction_two 1
example : boundedDerivedAction 3 0 = 𝟙 _ := boundedDerivedAction_three 0
example : boundedDerivedAction 3 1 = 𝟙 _ := boundedDerivedAction_three 1
example : IsIso (rightDerivedPlusCohomologyUnit forgetful boundedInput 0) := inferInstance

example : QuasiIso boundedAugmentation.hom := inferInstance
example : boundedInjectiveModel.obj.IsStrictlyGE 0 := inferInstance
example : homologyMap ((forgetful.mapHomologicalComplex (.up ℤ)).map boundedAugmentation.hom) 0 ≫
    (boundedForgetfulCohomologyIso 0).hom = rightDerivedPlusCohomologyUnit forgetful boundedInput 0 :=
  boundedForgetfulCohomologyIso_unit 0
example : rightDerivedPlusCohomologyUnit forgetful boundedInput 1 ≫
    (boundedForgetfulDerivedTargetIso 1).hom =
      (boundedModelExactTargetHomologyIso (𝟭 _) forgetful boundedInput 1).hom ≫
        forgetful.map (rightDerivedPlusCohomologyUnit (𝟭 _) boundedInput 1) :=
  boundedForgetfulDerivedTargetIso_unit 1

end HomologicalComplex.TwoCell.ZModFour
