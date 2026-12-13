/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.ComposableArrows.ReverseInterval
public import MathlibExt.Algebra.Homology.SpectralObject.Functor
public import MathlibExt.Algebra.Homology.SpectralObject.OppositeRecipe
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Opposite spectral objects over an order-dual index

An interval in cohomological degree `n` is the opposite reversed
interval in degree `-n`. Its connecting morphism is the opposite original
connecting morphism in degrees `-n₁,-n₀`. Naturality and the three exactness
conditions are the conditions with their directions reversed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite

universe uC vC uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I]

private theorem reverse_left_face (D : ComposableArrows Iᵒᵈ 2) :
    ((reverseIntervalFunctor I).map ((mapFunctorArrows Iᵒᵈ 0 1 0 2 2).app D)).unop =
      twoδ₁Toδ₀ (((orderDualEquivalence I).functor.map (D.map' 1 2)).unop)
        (((orderDualEquivalence I).functor.map (D.map' 0 1)).unop)
        (((orderDualEquivalence I).functor.map (D.map' 0 2)).unop)
        (Subsingleton.elim _ _) := by
  apply NatTrans.ext
  funext j
  exact Subsingleton.elim _ _

private theorem reverse_right_face (D : ComposableArrows Iᵒᵈ 2) :
    ((reverseIntervalFunctor I).map ((mapFunctorArrows Iᵒᵈ 0 2 1 2 2).app D)).unop =
      twoδ₂Toδ₁ (((orderDualEquivalence I).functor.map (D.map' 1 2)).unop)
        (((orderDualEquivalence I).functor.map (D.map' 0 1)).unop)
        (((orderDualEquivalence I).functor.map (D.map' 0 2)).unop)
        (Subsingleton.elim _ _) := by
  apply NatTrans.ext
  funext j
  exact Subsingleton.elim _ _

/-- Reverse the intervals in the order-dual index and negate
cohomological degree, using the opposite connecting maps. -/
protected def op (X : SpectralObject C I) : SpectralObject Cᵒᵖ Iᵒᵈ where
  H n := reverseIntervalFunctor I ⋙ (X.H (-n)).op
  δ' n₀ n₁ hn :=
    { app D :=
        (X.δ (((orderDualEquivalence I).functor.map (D.map' 1 2)).unop)
          (((orderDualEquivalence I).functor.map (D.map' 0 1)).unop)
          (-n₁) (-n₀) (by omega)).op
      naturality D D' α := by
        let f := ((orderDualEquivalence I).functor.map (D.map' 1 2)).unop
        let g := ((orderDualEquivalence I).functor.map (D.map' 0 1)).unop
        let f' := ((orderDualEquivalence I).functor.map (D'.map' 1 2)).unop
        let g' := ((orderDualEquivalence I).functor.map (D'.map' 0 1)).unop
        let a := ((reverseIntervalFunctor I).map ((functorArrows Iᵒᵈ 1 2 2).map α)).unop
        let b := ((reverseIntervalFunctor I).map ((functorArrows Iᵒᵈ 0 1 2).map α)).unop
        apply Quiver.Hom.unop_inj
        change X.δ f' g' (-n₁) (-n₀) (by omega) ≫ (X.H (-n₀)).map a =
          (X.H (-n₁)).map b ≫ X.δ f g (-n₁) (-n₀) (by omega)
        exact (X.δ_naturality f' g' f g a b (-n₁) (-n₀)
          (Subsingleton.elim _ _) (by omega)).symm }
  exact₁' n₀ n₁ hn D := by
    let f := ((orderDualEquivalence I).functor.map (D.map' 1 2)).unop
    let g := ((orderDualEquivalence I).functor.map (D.map' 0 1)).unop
    let fg := ((orderDualEquivalence I).functor.map (D.map' 0 2)).unop
    have hfg : f ≫ g = fg := Subsingleton.elim _ _
    change (mk₂ (X.δ f g (-n₁) (-n₀) (by omega)).op
      (((X.H (-n₁)).map ((reverseIntervalFunctor I).map
        ((mapFunctorArrows Iᵒᵈ 0 1 0 2 2).app D)).unop).op)).Exact
    rw [reverse_left_face]
    change ((X.sc₃ f g fg hfg (-n₁) (-n₀) (by omega)).op.toComposableArrows).Exact
    exact (X.exact₃ f g fg hfg (-n₁) (-n₀) (by omega)).op.exact_toComposableArrows
  exact₂' n D := by
    let f := ((orderDualEquivalence I).functor.map (D.map' 1 2)).unop
    let g := ((orderDualEquivalence I).functor.map (D.map' 0 1)).unop
    let fg := ((orderDualEquivalence I).functor.map (D.map' 0 2)).unop
    have hfg : f ≫ g = fg := Subsingleton.elim _ _
    change (mk₂ (((X.H (-n)).map ((reverseIntervalFunctor I).map
      ((mapFunctorArrows Iᵒᵈ 0 1 0 2 2).app D)).unop).op)
      (((X.H (-n)).map ((reverseIntervalFunctor I).map
        ((mapFunctorArrows Iᵒᵈ 0 2 1 2 2).app D)).unop).op)).Exact
    rw [reverse_left_face, reverse_right_face]
    change ((X.sc₂ f g fg hfg (-n)).op.toComposableArrows).Exact
    exact (X.exact₂ f g fg hfg (-n)).op.exact_toComposableArrows
  exact₃' n₀ n₁ hn D := by
    let f := ((orderDualEquivalence I).functor.map (D.map' 1 2)).unop
    let g := ((orderDualEquivalence I).functor.map (D.map' 0 1)).unop
    let fg := ((orderDualEquivalence I).functor.map (D.map' 0 2)).unop
    have hfg : f ≫ g = fg := Subsingleton.elim _ _
    change (mk₂ (((X.H (-n₀)).map ((reverseIntervalFunctor I).map
      ((mapFunctorArrows Iᵒᵈ 0 2 1 2 2).app D)).unop).op)
      (X.δ f g (-n₁) (-n₀) (by omega)).op).Exact
    rw [reverse_right_face]
    change ((X.sc₁ f g fg hfg (-n₁) (-n₀) (by omega)).op.toComposableArrows).Exact
    exact (X.exact₁ f g fg hfg (-n₁) (-n₀) (by omega)).op.exact_toComposableArrows

/-- The opposite interval is exactly the opposite reversed
interval, in the negated cohomological degree. -/
@[simp]
theorem op_H_obj (X : SpectralObject C I) (n : ℤ) (S : ComposableArrows Iᵒᵈ 1) :
    (X.op.H n).obj S =
      Opposite.op ((X.H (-n)).obj
        (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop))) := rfl

/-- The opposite connecting component has the reversed pair of
interval arrows and the adjacent degrees `-n₁,-n₀`. -/
@[simp]
theorem op_δ'_app (X : SpectralObject C I) (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁)
    (D : ComposableArrows Iᵒᵈ 2) :
    (X.op.δ' n₀ n₁ hn).app D =
      (X.δ (((orderDualEquivalence I).functor.map (D.map' 1 2)).unop)
        (((orderDualEquivalence I).functor.map (D.map' 0 1)).unop)
        (-n₁) (-n₀) (by omega)).op := rfl

/-- Opposite connecting maps reverse the interval arrows and
cohomological degrees while retaining their morphisms. -/
@[simp]
theorem op_δ (X : SpectralObject C I) {i j k : Iᵒᵈ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁) :
    X.op.δ f g n₀ n₁ hn =
      (X.δ (((orderDualEquivalence I).functor.map g).unop)
        (((orderDualEquivalence I).functor.map f).unop) (-n₁) (-n₀) (by omega)).op := rfl

/-- Reverse a spectral-object morphism on the same reversed
intervals in degree `-n`; its connecting square is the opposite square. -/
def opMap {X Y : SpectralObject C I} (φ : X ⟶ Y) : Y.op ⟶ X.op where
  hom n := Functor.whiskerLeft (reverseIntervalFunctor I) (NatTrans.op (φ.hom (-n)))
  comm := by
    intro n₀ n₁ hn i j k f g
    let f' := ((orderDualEquivalence I).functor.map g).unop
    let g' := ((orderDualEquivalence I).functor.map f).unop
    apply Quiver.Hom.unop_inj
    change (φ.hom (-n₁)).app (mk₁ g') ≫ Y.δ f' g' (-n₁) (-n₀) (by omega) =
      X.δ f' g' (-n₁) (-n₀) (by omega) ≫ (φ.hom (-n₀)).app (mk₁ f')
    exact (φ.comm (-n₁) (-n₀) (by omega) f' g').symm

/-- The opposite spectral-object morphism has the opposite original
component on the precise reversed interval and negated degree. -/
@[simp]
theorem opMap_hom_app {X Y : SpectralObject C I} (φ : X ⟶ Y)
    (n : ℤ) (S : ComposableArrows Iᵒᵈ 1) :
    ((opMap φ).hom n).app S =
      ((φ.hom (-n)).app
        (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop))).op := rfl

/-- Opposite spectral-object transport preserves identity maps. -/
@[simp]
theorem opMap_id (X : SpectralObject C I) : opMap (𝟙 X) = 𝟙 X.op := by
  apply Hom.ext
  funext n
  apply NatTrans.ext
  funext S
  exact op_id _

/-- Opposite spectral-object maps reverse the composition order. -/
@[simp]
theorem opMap_comp {X Y Z : SpectralObject C I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    opMap (φ ≫ ψ) = opMap ψ ≫ opMap φ := by
  apply Hom.ext
  funext n
  apply NatTrans.ext
  funext S
  exact op_comp _ _

/-- Opposite interval and degree reversal forms a functor on the opposite
category of the spectral objects. -/
def opFunctor : (SpectralObject C I)ᵒᵖ ⥤ SpectralObject Cᵒᵖ Iᵒᵈ where
  obj X := (Opposite.unop X).op
  map φ := opMap φ.unop
  map_id X := by simpa only [unop_id] using opMap_id (Opposite.unop X)
  map_comp φ ψ := opMap_comp ψ.unop φ.unop

local instance unop_coefficient_additive : (unopUnop C).Additive where
  map_add := by
    intro X Y f g
    change (f + g).unop.unop = f.unop.unop + g.unop.unop
    rw [unop_add, unop_add]

local instance unop_coefficient_preservesHomology : (unopUnop C).PreservesHomology := inferInstance

/-- Unop reverses the intervals and degree, using the opposite
construction followed by the double-opposite coefficient equivalence. -/
protected def unop (X : SpectralObject Cᵒᵖ I) : SpectralObject C Iᵒᵈ :=
  X.op.mapFunctor (unopUnop C)

/-- The unop interval is the same reversed interval in degree
`-n`, with its opposite coefficient object returned to the category. -/
@[simp]
theorem unop_H_obj (X : SpectralObject Cᵒᵖ I) (n : ℤ) (S : ComposableArrows Iᵒᵈ 1) :
    (X.unop.H n).obj S =
      Opposite.unop ((X.H (-n)).obj
        (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop))) := rfl

/-- The unop connecting map is the unop connecting map at the
reversed interval arrows and adjacent degrees `-n₁,-n₀`. -/
@[simp]
theorem unop_δ (X : SpectralObject Cᵒᵖ I) {i j k : Iᵒᵈ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁) :
    X.unop.δ f g n₀ n₁ hn =
      (X.δ (((orderDualEquivalence I).functor.map g).unop)
        (((orderDualEquivalence I).functor.map f).unop) (-n₁) (-n₀) (by omega)).unop := rfl

/-- Unop full spectral-object maps are obtained from the same opposite
maps by the exact double-opposite coefficient functor. -/
def unopMap {X Y : SpectralObject Cᵒᵖ I} (φ : X ⟶ Y) : Y.unop ⟶ X.unop :=
  (opMap φ).mapFunctor (unopUnop C)

/-- The unop spectral-object map is the unop component at its
reversed interval and degree `-n`. -/
@[simp]
theorem unopMap_hom_app {X Y : SpectralObject Cᵒᵖ I} (φ : X ⟶ Y)
    (n : ℤ) (S : ComposableArrows Iᵒᵈ 1) :
    ((unopMap φ).hom n).app S =
      ((φ.hom (-n)).app
        (mk₁ (((orderDualEquivalence I).functor.map S.hom).unop))).unop := rfl

/-- Unop spectral-object maps preserve the same identity maps. -/
@[simp]
theorem unopMap_id (X : SpectralObject Cᵒᵖ I) : unopMap (𝟙 X) = 𝟙 X.unop := by
  change (opMap (𝟙 X)).mapFunctor (unopUnop C) = 𝟙 _
  rw [opMap_id, Hom.mapFunctor_id]

/-- Unop reverses the composition order, through the same exact
double-opposite coefficient functor. -/
@[simp]
theorem unopMap_comp {X Y Z : SpectralObject Cᵒᵖ I} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    unopMap (φ ≫ ψ) = unopMap ψ ≫ unopMap φ := by
  change (opMap (φ ≫ ψ)).mapFunctor (unopUnop C) = _
  rw [opMap_comp, Hom.mapFunctor_comp]

/-- Unop interval and degree reversal forms the corresponding functor
on the opposite category of opposite-coefficient spectral objects. -/
def unopFunctor : (SpectralObject Cᵒᵖ I)ᵒᵖ ⥤ SpectralObject C Iᵒᵈ where
  obj X := (Opposite.unop X).unop
  map φ := unopMap φ.unop
  map_id X := by simpa only [unop_id] using unopMap_id (Opposite.unop X)
  map_comp φ ψ := unopMap_comp ψ.unop φ.unop

end CategoryTheory.Abelian.SpectralObject
