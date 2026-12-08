/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.CategoryHomology.BarAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Noninvertible coefficients for the terminal right adjoint

The terminal inclusion from `Fin 1` has target objects in universe zero and
target morphisms in universe one. Its unit coefficient is multiplication by
two on lifted integers. The original inverse bar map transports that
coefficient forward, and the original base maps induce quasi-isomorphisms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite
open CategoryTheory.CategoryHomology
open scoped Simplicial

namespace MathlibExtTest.CategoryTheory.CategoryHomology.BarAdjunctionTests

local instance : HasCoproducts.{0} (ModuleCat.{1} ℤ) := fun J =>
  (inferInstance : HasColimitsOfSize.{0, 0} (ModuleCat.{1} ℤ)).has_colimits_of_shape
    (Discrete J)

local instance : HasCoproducts.{1} (ModuleCat.{1} ℤ) := fun J =>
  (inferInstance : HasColimitsOfSize.{1, 1} (ModuleCat.{1} ℤ)).has_colimits_of_shape
    (Discrete J)

/-- Two objects with morphisms in the larger universe. -/
abbrev HigherHomSource : Type := ULiftHom.{1} (Fin 2)

local instance (x y : HigherHomSource) : Subsingleton (x ⟶ y) := by
  change Subsingleton (ULift.{1} (x.objDown ⟶ y.objDown))
  infer_instance

abbrev sourceZero : HigherHomSource := ULiftHom.objUp (0 : Fin 2)
abbrev sourceOne : HigherHomSource := ULiftHom.objUp (1 : Fin 2)

def sourceArrow : sourceZero ⟶ sourceOne :=
  ULift.up (homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

abbrev integerModule : ModuleCat.{1} ℤ := ModuleCat.of ℤ (ULift.{1} ℤ)

/-- The concrete noninvertible coefficient arrow. -/
def timesTwo : integerModule ⟶ integerModule :=
  ModuleCat.ofHom ((2 : ℤ) •
    (LinearMap.id : ULift.{1} ℤ →ₗ[ℤ] ULift.{1} ℤ))

theorem timesTwo_apply_down (m : ℤ) : (timesTwo (ULift.up m)).down = 2 * m := by
  change (2 : ℤ) • m = 2 * m
  exact smul_eq_mul _ _

def sourceCoefficients : HigherHomSource ⥤ ModuleCat.{1} ℤ :=
  ULiftHom.down ⋙ ComposableArrows.mk₁ timesTwo

/-- Every object maps to the actual terminal object. -/
def terminalArrow (x : HigherHomSource) : x ⟶ sourceOne :=
  ULift.up (homOfLE x.objDown.le_last)

def terminalInclusion : Fin 1 ⥤ HigherHomSource :=
  (Functor.const (Fin 1)).obj sourceOne

def terminalRetraction : HigherHomSource ⥤ Fin 1 :=
  (Functor.const HigherHomSource).obj 0

/-- The hom-set equivalence uses the actual arrow into object one. -/
def terminalHomEquiv (x : HigherHomSource) (y : Fin 1) :
    (terminalRetraction.obj x ⟶ y) ≃ (x ⟶ terminalInclusion.obj y) where
  toFun _ := terminalArrow x
  invFun _ := homOfLE y.zero_le
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The terminal inclusion is the right adjoint of the actual constant retraction. -/
def terminalAdjunction : terminalRetraction ⊣ terminalInclusion :=
  Adjunction.mkOfHomEquiv
    { homEquiv := terminalHomEquiv
      homEquiv_naturality_left_symm := by
        intros
        exact Subsingleton.elim _ _
      homEquiv_naturality_right := by
        intros
        exact Subsingleton.elim _ _ }

private theorem terminalAdjunction_unit_zero :
    terminalAdjunction.unit.app sourceZero = sourceArrow :=
  Subsingleton.elim _ _

private theorem timesTwo_not_isIso : ¬ IsIso timesTwo := by
  intro h
  let _ : IsIso timesTwo := h
  have hs : Function.Surjective timesTwo :=
    (ModuleCat.epi_iff_surjective timesTwo).mp inferInstance
  obtain ⟨⟨m⟩, hm⟩ := hs (ULift.up (1 : ℤ))
  have hValue : 2 * m = 1 :=
    (timesTwo_apply_down m).symm.trans (congrArg ULift.down hm)
  exact (by decide : ¬ (2 : ℤ) ∣ 1) ⟨m, hValue.symm⟩

/-- The ordinary Hom endpoint retains the positive morphism universe. -/
example : (sourceZero ⟶ sourceOne) = ULift.{1} ((0 : Fin 2) ⟶ (1 : Fin 2)) :=
  rfl

/-- The actual unit coefficient is not invertible. -/
example : ¬ IsIso ((coefficientAdjunctionUnitMap terminalAdjunction
    sourceCoefficients).app sourceZero) := by
  rw [coefficientAdjunctionUnitMap_app, terminalAdjunction_unit_zero]
  exact timesTwo_not_isIso

/-- The unit transports every original integer forward by multiplication by two. -/
example (m : ℤ) :
    (((coefficientAdjunctionUnitMap terminalAdjunction sourceCoefficients).app sourceZero)
      (ULift.up m)).down = 2 * m := by
  rw [coefficientAdjunctionUnitMap_app, terminalAdjunction_unit_zero]
  exact timesTwo_apply_down m

/-- The inverse sends the degree-zero generator to the terminal summand with coefficient `2*m`. -/
example (m : ℤ) :
    ((coefficientBarAdjunctionInverseSimplicialMap terminalAdjunction sourceCoefficients).app
      (op ⦋0⦌)) ((coefficientBarι sourceCoefficients (ComposableArrows.mk₀ sourceZero))
        (ULift.up m)) =
      (coefficientBarι (terminalInclusion ⋙ sourceCoefficients)
        (ComposableArrows.mk₀ (0 : Fin 1))) (ULift.up (2 * m)) := by
  let c := ComposableArrows.mk₀ sourceZero
  let d := (terminalRetraction.mapComposableArrows 0).obj c
  let j : integerModule ⟶ coefficientBarObj sourceCoefficients 0 :=
    coefficientBarι sourceCoefficients c
  let k : integerModule ⟶ coefficientBarObj (terminalInclusion ⋙ sourceCoefficients) 0 :=
    coefficientBarι (terminalInclusion ⋙ sourceCoefficients) (ComposableArrows.mk₀ (0 : Fin 1))
  let ψ : coefficientBarObj sourceCoefficients 0 ⟶
      coefficientBarObj (terminalInclusion ⋙ sourceCoefficients) 0 :=
    (coefficientBarAdjunctionInverseSimplicialMap terminalAdjunction sourceCoefficients).app
      (op ⦋0⦌)
  have hUnit : terminalAdjunction.unit.app c.left = sourceArrow := by
    exact terminalAdjunction_unit_zero
  have hCoefficient : sourceCoefficients.map (terminalAdjunction.unit.app c.left) =
      timesTwo :=
    (congrArg (fun f : sourceZero ⟶ sourceOne => sourceCoefficients.map f) hUnit).trans
      (show sourceCoefficients.map sourceArrow = timesTwo from rfl)
  have hTarget : coefficientBarι (terminalInclusion ⋙ sourceCoefficients) d = k := rfl
  have hGenerator : j ≫ ψ =
      sourceCoefficients.map (terminalAdjunction.unit.app c.left) ≫
        coefficientBarι (terminalInclusion ⋙ sourceCoefficients) d :=
    coefficientBarAdjunctionInverseSimplicialMap_generator terminalAdjunction sourceCoefficients c
  have hTriangle : j ≫ ψ = timesTwo ≫ k :=
    hGenerator.trans
      ((congrArg (fun f : integerModule ⟶ integerModule =>
        f ≫ coefficientBarι (terminalInclusion ⋙ sourceCoefficients) d) hCoefficient).trans
          (congrArg (fun f : integerModule ⟶
              coefficientBarObj (terminalInclusion ⋙ sourceCoefficients) 0 =>
            timesTwo ≫ f) hTarget))
  have hValue := congrArg
    (fun f : integerModule ⟶ coefficientBarObj (terminalInclusion ⋙ sourceCoefficients) 0 =>
      f (ULift.up m)) hTriangle
  have hm : timesTwo (ULift.up m) = ULift.up (2 * m) := by
    apply ULift.ext
    exact timesTwo_apply_down m
  exact (ModuleCat.comp_apply j ψ (ULift.up m)).symm.trans
    (hValue.trans ((ModuleCat.comp_apply timesTwo k (ULift.up m)).trans (congrArg k hm)))

/-- The original alternating base map accepts the independent Hom levels and these coefficients. -/
example : QuasiIso (coefficientBarBaseComplexMap terminalInclusion sourceCoefficients) :=
  coefficientBarBaseComplexMap_quasiIso_of_adjunction terminalAdjunction sourceCoefficients

/-- The quasi-isomorphism is also the original normalized base map. -/
example : QuasiIso ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{1} ℤ)).map
    (coefficientBarBaseSimplicialMap terminalInclusion sourceCoefficients)) :=
  normalizedCoefficientBarBaseMap_quasiIso_of_adjunction terminalAdjunction sourceCoefficients

/-- All natural degrees compare the original terminal bar with the original source bar. -/
example (n : ℕ) : homologyWithCoefficients (terminalInclusion ⋙ sourceCoefficients) n ≅
    homologyWithCoefficients sourceCoefficients n :=
  coefficientHomologyIsoOfAdjunction terminalAdjunction sourceCoefficients n

/-- The two constant endpoints have source Hom universe zero and target Hom universe one. -/
def mixedUniversePrismTrans :
    (Functor.const (Fin 1)).obj sourceZero ⟶ (Functor.const (Fin 1)).obj sourceOne :=
  (Functor.const (Fin 1)).map sourceArrow

/-- The direct mixed-universe raw prism is the actual nonidentity edge in degree zero. -/
example : coefficientBarPrismChain mixedUniversePrismTrans (0 : Fin 1)
    (ComposableArrows.mk₀ (0 : Fin 1)) = ComposableArrows.mk₁ sourceArrow :=
  coefficientBarPrismChain_degree_zero mixedUniversePrismTrans (0 : Fin 1)

/-- Its homotopy inclusion starts with `N(sourceZero)` and crosses by multiplication by two. -/
example :
    (coefficientBarι ((Functor.const (Fin 1)).obj sourceZero ⋙ sourceCoefficients)
        (ComposableArrows.mk₀ (0 : Fin 1)) ≫
      (coefficientBarBaseSimplicialHomotopyOfNatTrans mixedUniversePrismTrans
        sourceCoefficients).h (0 : Fin 1)) ≫
      coefficientBarFace sourceCoefficients (0 : Fin 2) =
    timesTwo ≫ coefficientBarι sourceCoefficients
      ((nerve HigherHomSource).δ (0 : Fin 2) (ComposableArrows.mk₁ sourceArrow)) := by
  have h : coefficientBarι ((Functor.const (Fin 1)).obj sourceZero ⋙ sourceCoefficients)
        (ComposableArrows.mk₀ (0 : Fin 1)) ≫
      (coefficientBarBaseSimplicialHomotopyOfNatTrans mixedUniversePrismTrans
        sourceCoefficients).h (0 : Fin 1) =
      coefficientBarι sourceCoefficients (ComposableArrows.mk₁ sourceArrow) :=
    coefficientBarBaseSimplicialHomotopyOfNatTrans_degree_zero
      mixedUniversePrismTrans sourceCoefficients (0 : Fin 1)
  rw [h]
  exact coefficientBarι_face_zero sourceCoefficients (ComposableArrows.mk₁ sourceArrow)

end MathlibExtTest.CategoryTheory.CategoryHomology.BarAdjunctionTests

end

end
