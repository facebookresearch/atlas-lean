/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceClosedStructure
public import MathlibExt.AlgebraicTopology.ModelCategory.ProducedDerivedEnrichedComposition
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenEnrichedParametrizedLocalization

/-!
# Closed scalar localization and enriched parameter clients

Source tensor criteria and tensor/cotensor adjunctions produce the scalar closed
structure, enrichment and full parameter adjunction together. The remaining
clients retain the literal projection tensorator, formal weak inverses in both
parameter categories, and the original derived unit and counit.
-/

@[expose] public section

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory HomotopicalAlgebra Opposite
open ChosenEnrichedParameterAdjunction
open ChosenEnrichedParametrizedLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

local notation "γV" => MorphismProperty.Q (weakEquivalences V)
local notation "γC" => MorphismProperty.Q (weakEquivalences C)
local notation "HoV" => MorphismProperty.Localization (weakEquivalences V)
local notation "HoC" => MorphismProperty.Localization (weakEquivalences C)

example [DerivedTensorSource.TensorCriteria V] [SymmetricCategory V] [MonoidalClosed V]
    [IsClosedSymmetricMonoidalModelCategory V]
    (d : TensorData (V := V) (C := C))
    (qv : CofibrantReplacementData (C := V)) (rv : FibrantReplacementData (C := V))
    (qc : CofibrantReplacementData (C := C)) (rc : FibrantReplacementData (C := C)) :
    letI : MonoidalCategory HoV := DerivedTensorSource.MonoidalHo.monoidalCategory qv
    MonoidalClosed HoV × EnrichedCategory HoV HoC ×
      (tensorFunctor d qc qv rc ⊣₂ homFunctor d qc rc) := by
  let _ : MonoidalCategory HoV := DerivedTensorSource.MonoidalHo.monoidalCategory qv
  exact ⟨DerivedTensorSource.MonoidalHo.monoidalClosed qv rv,
    ProducedDerivedEnrichedComposition.enrichment qv qc rc (pointsetData d),
    parametrizedAdjunction d qc qv rc⟩

example [DerivedTensorSource.TensorCriteria V] (qv : CofibrantReplacementData (C := V))
    (X Y : V) :
    letI : MonoidalCategory HoV := DerivedTensorSource.MonoidalHo.monoidalCategory qv
    letI := DerivedTensorSource.MonoidalHo.projectionLaxMonoidal qv
    Functor.LaxMonoidal.ε (γV) = 𝟙 ((γV).obj (𝟙_ V)) ∧
      Functor.LaxMonoidal.μ (γV) X Y =
        (DerivedTensorSource.comparison qv X Y).hom ≫
          (γV).map (qv.q.app X ⊗ₘ qv.q.app Y) := by
  exact ⟨DerivedTensorSource.MonoidalHo.projection_unit_eq qv,
    DerivedTensorSource.MonoidalHo.projection_tensor_eq qv X Y⟩

example (d : TensorData (V := V) (C := C))
    (qc : CofibrantReplacementData (C := C)) (qv : CofibrantReplacementData (C := V))
    (rc : FibrantReplacementData (C := C)) (X Y : C)
    {M M' : V} (f : M ⟶ M') [WeakEquivalence f]
    (g : (tensorDerived d qc qv X).obj ((γV).obj M) ⟶ (γC).obj Y) :
    let e : (γV).obj M ≅ (γV).obj M' :=
      Localization.isoOfHom (γV) (weakEquivalences V) f (mem_weakEquivalences f)
    parameterHomEquiv d qc qv rc X ((γV).obj M') Y
        ((tensorDerived d qc qv X).map e.inv ≫ g) =
      e.inv ≫ parameterHomEquiv d qc qv rc X ((γV).obj M) Y g := by
  exact parameterHomEquiv_parameter d qc qv rc X _ Y g

example (d : TensorData (V := V) (C := C))
    (qc : CofibrantReplacementData (C := C)) (qv : CofibrantReplacementData (C := V))
    (rc : FibrantReplacementData (C := C)) {X X' : C} (f : X ⟶ X') [WeakEquivalence f]
    (M : HoV) (Y : HoC) (g : ((tensorFunctor d qc qv rc).obj ((γC).obj X)).obj M ⟶ Y) :
    let e : (γC).obj X ≅ (γC).obj X' :=
      Localization.isoOfHom (γC) (weakEquivalences C) f (mem_weakEquivalences f)
    (parametrizedAdjunction d qc qv rc).homEquiv
        (((tensorFunctor d qc qv rc).map e.inv).app M ≫ g) =
      (parametrizedAdjunction d qc qv rc).homEquiv g ≫
        ((homFunctor d qc rc).map e.inv.op).app Y := by
  exact (parametrizedAdjunction d qc qv rc).homEquiv_naturality_one _ g

example (d : TensorData (V := V) (C := C))
    (qc : CofibrantReplacementData (C := C)) (qv : CofibrantReplacementData (C := V))
    (rc : FibrantReplacementData (C := C)) (X : C) (M : HoV) (Y : HoC) :
    (nativeAdjunction d qc qv rc X).unit.app M =
        (adjunction d qc qv rc X).unit.app M ≫
          (rightIso d qc rc X).hom.app ((tensorDerived d qc qv X).obj M) ∧
      (nativeAdjunction d qc qv rc X).counit.app Y =
        (tensorDerived d qc qv X).map ((rightIso d qc rc X).inv.app Y) ≫
          (adjunction d qc qv rc X).counit.app Y := by
  exact ⟨nativeAdjunction_unit d qc qv rc X M, nativeAdjunction_counit d qc qv rc X Y⟩
