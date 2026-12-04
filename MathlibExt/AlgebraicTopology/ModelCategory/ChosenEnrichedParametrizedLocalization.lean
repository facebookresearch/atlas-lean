/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenEnrichedParameterAdjunction
public import MathlibExt.CategoryTheory.Adjunction.ParametrizedFromRight

/-!
# The full three-variable chosen tensor/Hom localized adjunction

The pointset tensor/cotensor data first produce the full localized Q/R Hom
bifunctor. Each of its right slices is compared with the chosen right derived
Hom by the actual localization universal property. Transporting the original
derived adjunction across this constructed comparison gives left adjoints to
every localized right slice. Conjugate mates construct their full parameter
functor and prove all three Hom naturalities, retaining the original choices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.ChosenEnrichedParametrizedLocalization

open ChosenEnrichedParameterAdjunction

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  (d : TensorData (V := V) (C := C))
  (qc : CofibrantReplacementData (C := C))
  (qv : CofibrantReplacementData (C := V))
  (rc : FibrantReplacementData (C := C))

/-- The complete right bifunctor uses the original Q/R Hom and earned weak inversion. -/
def homFunctor :
    (weakEquivalences C).Localizationᵒᵖ ⥤ (weakEquivalences C).Localization ⥤
      (weakEquivalences V).Localization :=
  ChosenEnrichedHomLocalization.derived qc rc
    (EnrichedHomClassesFromAdjunctions.compatibility (pointsetData d))

/-- The two actual localization comparisons construct the right-slice natural isomorphism. -/
def rightIso (X : C) : homDerived d qc rc X ≅
    (homFunctor d qc rc).obj (op ((weakEquivalences C).Q.obj X)) := by
  let F := rc.R ⋙ eCoyoneda V (qc.Q.obj X) ⋙ (weakEquivalences V).Q
  let : Localization.Lifting (weakEquivalences C).Q (weakEquivalences C) F
      (homDerived d qc rc X) :=
    { iso := eqToIso (homDerived_projection d qc rc X) }
  let : Localization.Lifting (weakEquivalences C).Q (weakEquivalences C) F
      ((homFunctor d qc rc).obj (op ((weakEquivalences C).Q.obj X))) :=
    { iso := (ChosenEnrichedHomLocalization.comparison qc rc
        (EnrichedHomClassesFromAdjunctions.compatibility (pointsetData d))).app (op X) }
  exact Localization.liftNatIso (weakEquivalences C).Q (weakEquivalences C) F F
    (homDerived d qc rc X)
    ((homFunctor d qc rc).obj (op ((weakEquivalences C).Q.obj X))) (Iso.refl F)

/-- The original derived adjunction is transported across that earned full right comparison. -/
def nativeAdjunction (X : C) : tensorDerived d qc qv X ⊣
    (homFunctor d qc rc).obj (op ((weakEquivalences C).Q.obj X)) :=
  (adjunction d qc qv rc X).ofNatIsoRight (rightIso d qc rc X)

/-- The chosen original coefficient object behind each canonical localization object. -/
def sourceObject (X : (weakEquivalences C).Localization) : C := by
  rcases X with ⟨⟨X⟩⟩
  exact X

/-- Left slices retain coefficient Q and parameter Q on every localized coefficient object. -/
def leftSlice (X : (weakEquivalences C).Localization) :
    (weakEquivalences V).Localization ⥤ (weakEquivalences C).Localization :=
  tensorDerived d qc qv (sourceObject X)

/-- Every right slice has a left adjoint constructed from the same original tensor and Q/R maps. -/
def sliceAdjunction (X : (weakEquivalences C).Localization) :
    leftSlice d qc qv X ⊣ (homFunctor d qc rc).obj (op X) := by
  rcases X with ⟨⟨X⟩⟩
  exact nativeAdjunction d qc qv rc X

/-- Conjugate mates construct the complete localized coefficient functor on the left. -/
def tensorFunctor :
    (weakEquivalences C).Localization ⥤ (weakEquivalences V).Localization ⥤
      (weakEquivalences C).Localization :=
  Adjunction.ParametrizedFromRight.leftFunctor (homFunctor d qc rc)
    (leftSlice d qc qv) (sliceAdjunction d qc qv rc)

/-- The full three-variable derived tensor/Hom adjunction is constructed, not assumed. -/
def parametrizedAdjunction : tensorFunctor d qc qv rc ⊣₂ homFunctor d qc rc :=
  Adjunction.ParametrizedFromRight.parametrizedAdjunction (homFunctor d qc rc)
    (leftSlice d qc qv) (sliceAdjunction d qc qv rc)

/-- Every original coefficient keeps the same chosen derived tensor adjunction and right iso. -/
theorem parametrizedAdjunction_native (X : C) :
    (parametrizedAdjunction d qc qv rc).adj ((weakEquivalences C).Q.obj X) =
      nativeAdjunction d qc qv rc X :=
  rfl

/-- The native unit retains the original derived unit and the earned right comparison. -/
theorem nativeAdjunction_unit (X : C) (M : (weakEquivalences V).Localization) :
    (nativeAdjunction d qc qv rc X).unit.app M =
      (adjunction d qc qv rc X).unit.app M ≫
        (rightIso d qc rc X).hom.app ((tensorDerived d qc qv X).obj M) :=
  rfl

/-- The native counit retains the inverse right comparison and the original derived counit. -/
theorem nativeAdjunction_counit (X : C) (Y : (weakEquivalences C).Localization) :
    (nativeAdjunction d qc qv rc X).counit.app Y =
      (tensorDerived d qc qv X).map ((rightIso d qc rc X).inv.app Y) ≫
        (adjunction d qc qv rc X).counit.app Y :=
  rfl

end HomotopicalAlgebra.ChosenEnrichedParametrizedLocalization
