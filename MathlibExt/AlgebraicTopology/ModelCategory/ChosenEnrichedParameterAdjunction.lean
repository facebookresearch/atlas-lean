/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedHomClassesFromAdjunctions
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementHomComparison
public import Mathlib.CategoryTheory.Adjunction.Parametrized

/-!
# Arbitrary-parameter derived tensor/Hom adjunctions with the chosen replacements

The original tensor/Hom parametrized adjunction and its fixed-cofibrant
pushout-product branches produce the required Quillen adjunction. Its actual
derived adjunction retains independent coefficient Q, parameter Q and target R.
Every localized parameter is allowed. The Hom functions, their two ordinary
naturality equations and their represented-map formulas use the original
adjunct function and the original q/r inverses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.ChosenEnrichedParameterAdjunction

open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence
open ChosenReplacementHomComparison

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

/-- The original full external tensor/Hom adjunction, cotensor, and class conditions. -/
structure TensorData where
  /-- The literal external tensor bifunctor. -/
  tensor : C ⥤ V ⥤ C
  /-- Its original full parametrized adjunction to the enriched Hom bifunctor. -/
  tensorHom : tensor ⊣₂ eHomFunctor V C
  /-- The literal dual cotensor left adjoints. -/
  cotensor (Y : C) : V ⥤ Cᵒᵖ
  /-- The original dual cotensor/Hom adjunction. -/
  cotensorHom (Y : C) : cotensor Y ⊣ (eHomFunctor V C).flip.obj Y
  /-- The original fixed-cofibrant tensor cofibration branch. -/
  tensorCof (X : C) [IsCofibrant X] {M M' : V} (i : M ⟶ M')
      (hi : cofibrations V i) : cofibrations C ((tensor.obj X).map i)
  /-- The original fixed-cofibrant tensor trivial-cofibration branch. -/
  tensorTrivialCof (X : C) [IsCofibrant X] {M M' : V} (i : M ⟶ M')
      (hi : trivialCofibrations V i) : trivialCofibrations C ((tensor.obj X).map i)
  /-- The original fixed-fibrant dual cotensor cofibration branch. -/
  cotensorCof (Y : C) [IsFibrant Y] {M M' : V} (i : M ⟶ M')
      (hi : cofibrations V i) : cofibrations Cᵒᵖ ((cotensor Y).map i)

/-- The full source data produce the pointset Hom class conditions without a Hom-W premise. -/
def pointsetData (d : TensorData (V := V) (C := C)) :
    EnrichedHomClassesFromAdjunctions.PointsetData (V := V) (C := C) where
  tensor X := d.tensor.obj X
  tensorAdj X := d.tensorHom.adj X
  cotensor := d.cotensor
  cotensorAdj := d.cotensorHom
  tensorCof := d.tensorCof
  cotensorCof := d.cotensorCof

/-- The original fixed-cofibrant tensor branches construct its Quillen adjunction. -/
theorem tensor_isQuillen (d : TensorData (V := V) (C := C))
    (X : C) [IsCofibrant X] : (d.tensorHom.adj X).IsQuillenAdjunction where
  preservesCofibrations := by
    intro M M' i hi
    exact d.tensorCof X i hi
  preservesTrivialCofibrations := by
    intro M M' i hi
    exact d.tensorTrivialCof X i hi

variable (d : TensorData (V := V) (C := C))
  (qc : CofibrantReplacementData (C := C))
  (qv : CofibrantReplacementData (C := V))
  (rc : FibrantReplacementData (C := C))

/-- Chosen coefficient cofibrancy earns the literal original tensor Quillen adjunction. -/
theorem chosen_isQuillen (X : C) :
    (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := by
  let : IsCofibrant (qc.Q.obj X) := qc.q_cofibrant X
  exact tensor_isQuillen d (qc.Q.obj X)

/-- The left functor uses the original tensor on coefficient Q and parameter Q. -/
def tensorDerived (X : C) :
    (weakEquivalences V).Localization ⥤ (weakEquivalences C).Localization := by
  let : (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := chosen_isQuillen d qc X
  exact left (d.tensorHom.adj (qc.Q.obj X)) qv

/-- The right functor is the literal enriched Hom out of coefficient Q and into target R. -/
def homDerived (X : C) :
    (weakEquivalences C).Localization ⥤ (weakEquivalences V).Localization := by
  let : (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := chosen_isQuillen d qc X
  exact right (d.tensorHom.adj (qc.Q.obj X)) rc

/-- The actual original Quillen adjunction constructs the derived arbitrary-parameter adjunction. -/
def adjunction (X : C) : tensorDerived d qc qv X ⊣ homDerived d qc rc X := by
  let : (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := chosen_isQuillen d qc X
  exact chosenAdjunction (d.tensorHom.adj (qc.Q.obj X)) qv rc

/-- The right projection retains the entire original target R and full coefficient-Q Hom. -/
theorem homDerived_projection (X : C) :
    (weakEquivalences C).Q ⋙ homDerived d qc rc X =
      rc.R ⋙ eCoyoneda V (qc.Q.obj X) ⋙ (weakEquivalences V).Q := by
  let : (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := chosen_isQuillen d qc X
  exact right_projection (d.tensorHom.adj (qc.Q.obj X)) rc

/-- The value comparison is constructed from that whole original projection equality. -/
def homValueIso (X Y : C) :
    (homDerived d qc rc X).obj ((weakEquivalences C).Q.obj Y) ≅
      (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y) :=
  (eqToIso (homDerived_projection d qc rc X)).app Y

/-- The full value comparison is natural for the original R-image of every target arrow. -/
theorem homValueIso_naturality (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (homDerived d qc rc X).map ((weakEquivalences C).Q.map g) ≫
        (homValueIso d qc rc X Y').hom =
      (homValueIso d qc rc X Y).hom ≫
        (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) := by
  have h := (eqToIso (homDerived_projection d qc rc X)).hom.naturality g
  change (homDerived d qc rc X).map ((weakEquivalences C).Q.map g) ≫
      (homValueIso d qc rc X Y').hom =
    (homValueIso d qc rc X Y).hom ≫
      (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) at h
  exact h

/-- Every localized parameter has the constructed original tensor/Hom derived bijection. -/
def parameterHomEquiv (X : C) (M : (weakEquivalences V).Localization) (Y : C) :
    ((tensorDerived d qc qv X).obj M ⟶ (weakEquivalences C).Q.obj Y) ≃
      (M ⟶ (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y)) :=
  ((adjunction d qc qv rc X).homEquiv M ((weakEquivalences C).Q.obj Y)).trans
    { toFun f := f ≫ (homValueIso d qc rc X Y).hom
      invFun g := g ≫ (homValueIso d qc rc X Y).inv
      left_inv f := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv g := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] }

/-- The full Hom function is the actual derived adjunct followed by the value comparison. -/
theorem parameterHomEquiv_apply (X : C) (M : (weakEquivalences V).Localization) (Y : C)
    (f : (tensorDerived d qc qv X).obj M ⟶ (weakEquivalences C).Q.obj Y) :
    parameterHomEquiv d qc qv rc X M Y f =
      (adjunction d qc qv rc X).homEquiv M ((weakEquivalences C).Q.obj Y) f ≫
        (homValueIso d qc rc X Y).hom :=
  rfl

/-- Naturality includes every arrow of the localized parameter category. -/
theorem parameterHomEquiv_parameter (X : C)
    {M M' : (weakEquivalences V).Localization} (a : M ⟶ M') (Y : C)
    (f : (tensorDerived d qc qv X).obj M' ⟶ (weakEquivalences C).Q.obj Y) :
    parameterHomEquiv d qc qv rc X M Y ((tensorDerived d qc qv X).map a ≫ f) =
      a ≫ parameterHomEquiv d qc qv rc X M' Y f := by
  rw [parameterHomEquiv_apply, parameterHomEquiv_apply]
  have h := (adjunction d qc qv rc X).homEquiv_naturality_left a f
  exact (congrArg (fun k => k ≫ (homValueIso d qc rc X Y).hom) h).trans
    (Category.assoc _ _ _)

/-- Target naturality retains the original target R map on the full enriched Hom. -/
theorem parameterHomEquiv_target (X : C) (M : (weakEquivalences V).Localization)
    {Y Y' : C} (g : Y ⟶ Y')
    (f : (tensorDerived d qc qv X).obj M ⟶ (weakEquivalences C).Q.obj Y) :
    parameterHomEquiv d qc qv rc X M Y' (f ≫ (weakEquivalences C).Q.map g) =
      parameterHomEquiv d qc qv rc X M Y f ≫
        (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) := by
  rw [parameterHomEquiv_apply, parameterHomEquiv_apply,
    Adjunction.homEquiv_naturality_right, Category.assoc, homValueIso_naturality]
  exact (Category.assoc _ _ _).symm

/-- On every original parameter representative, the full Hom function retains its original
adjunct and both original replacement inverses. -/
theorem parameterHomEquiv_representative (X : C) (M : V) (Y : C)
    (f : (d.tensor.obj (qc.Q.obj X)).obj (qv.Q.obj M) ⟶ rc.R.obj Y) :
    parameterHomEquiv d qc qv rc X ((weakEquivalences V).Q.obj M) Y
        ((weakEquivalences C).Q.map f ≫ (targetReplacementIso rc Y).inv) =
      ((sourceReplacementIso qv M).inv ≫
        (weakEquivalences V).Q.map
          ((d.tensorHom.adj (qc.Q.obj X)).homEquiv (qv.Q.obj M) (rc.R.obj Y) f)) ≫
            (homValueIso d qc rc X Y).hom := by
  let : (d.tensorHom.adj (qc.Q.obj X)).IsQuillenAdjunction := chosen_isQuillen d qc X
  rw [parameterHomEquiv_apply]
  exact congrArg (fun k => k ≫ (homValueIso d qc rc X Y).hom)
    (homEquiv_replacement_map (d.tensorHom.adj (qc.Q.obj X)) qv rc M Y f)

end HomotopicalAlgebra.ChosenEnrichedParameterAdjunction
