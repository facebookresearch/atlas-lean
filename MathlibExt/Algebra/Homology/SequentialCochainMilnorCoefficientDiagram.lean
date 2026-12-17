/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorCoefficient
public import MathlibExt.Algebra.Homology.ShortComplex.PointwiseShortExactRow
public import MathlibExt.Algebra.Homology.ShortComplex.ProjectiveLiftCorrection

/-!
# Canonical Milnor rows over a diagram of coefficients

An actual diagram of additive coefficients gives a diagram of canonical
Milnor sequences for the same original cochain tower. Native diagram
equivalence and the proved pointwise kernel construction form a short
exact row of coefficient diagrams. Arbitrary transformations of those
diagrams retain the original three coefficient maps, and native
projective-lift corrections apply to this actual row.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe uI vI uC vC uD vD
variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [HasExactLimitsOfShape (Discrete ℕ) D]
  (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
  (s : ∀ k : ℕ, ∀ i : ℤ, (T.obj (op k)).X i ⟶ (T.obj (op (k+1))).X i)
  (hs : ∀ k : ℕ, ∀ i : ℤ,
    s k i ≫ (T.map (homOfLE (Nat.le_succ k)).op).f i = 𝟙 _)

local instance coefficientDiagramCochainLimits : HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ) :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

local instance coefficientDiagramHomologyLimits : HasLimitsOfShape ℕᵒᵖ D :=
  ⟨fun U => hasLimit_of_sequential_product_and_kernel U⟩

/-- An original coefficient diagram gives the same tower's actual canonical Milnor diagram. -/
abbrev sequentialCochainMilnorCoefficientDiagram (Φ : I ⥤ (C ⥤+ D)) (n : ℤ) :
    I ⥤ ShortComplex D :=
  Φ ⋙ sequentialCochainMilnorCoefficientFunctor T s hs n

/-- The native inverse equivalence forms the original Milnor row of coefficient diagrams. -/
abbrev sequentialCochainMilnorCoefficientRow (Φ : I ⥤ (C ⥤+ D)) (n : ℤ) :
    ShortComplex (I ⥤ D) :=
  ShortComplex.pointwiseShortExactRow (sequentialCochainMilnorCoefficientDiagram T s hs Φ n)

/-- The actual row is short exact, using earned exactness at every original coefficient. -/
theorem sequentialCochainMilnorCoefficientRow_shortExact (Φ : I ⥤ (C ⥤+ D)) (n : ℤ) :
    (sequentialCochainMilnorCoefficientRow T s hs Φ n).ShortExact :=
  ShortComplex.pointwiseShortExactRow_shortExact _
    (fun i => sequentialCochainCoefficientMilnor_shortExact T s hs (Φ.obj i).obj n)

/-- An original transformation of coefficient diagrams gives the original Milnor row map. -/
def sequentialCochainMilnorCoefficientRowMap {Φ Ψ : I ⥤ (C ⥤+ D)}
    (α : Φ ⟶ Ψ) (n : ℤ) :
    sequentialCochainMilnorCoefficientRow T s hs Φ n ⟶
      sequentialCochainMilnorCoefficientRow T s hs Ψ n :=
  ShortComplex.pointwiseShortExactRowMap
    (Functor.whiskerRight α (sequentialCochainMilnorCoefficientFunctor T s hs n))

/-- The row's original left component is the actual coefficient lim-one map at every index. -/
@[simp]
theorem sequentialCochainMilnorCoefficientRowMap_τ₁_app
    {Φ Ψ : I ⥤ (C ⥤+ D)} (α : Φ ⟶ Ψ) (n : ℤ) (i : I) :
    (sequentialCochainMilnorCoefficientRowMap T s hs α n).τ₁.app i =
      (sequentialCochainMilnorCoefficientMap T s hs (α.app i).hom n).τ₁ := rfl

/-- The row's original middle component is homology of the actual coefficient limit map. -/
@[simp]
theorem sequentialCochainMilnorCoefficientRowMap_τ₂_app
    {Φ Ψ : I ⥤ (C ⥤+ D)} (α : Φ ⟶ Ψ) (n : ℤ) (i : I) :
    (sequentialCochainMilnorCoefficientRowMap T s hs α n).τ₂.app i =
      homologyMap (limMap (sequentialCochainCoefficientTowerMap T (α.app i).hom)) n := rfl

/-- The row's original right component is the actual coefficient homology-limit map. -/
@[simp]
theorem sequentialCochainMilnorCoefficientRowMap_τ₃_app
    {Φ Ψ : I ⥤ (C ⥤+ D)} (α : Φ ⟶ Ψ) (n : ℤ) (i : I) :
    (sequentialCochainMilnorCoefficientRowMap T s hs α n).τ₃.app i =
      limMap (Functor.whiskerRight (sequentialCochainCoefficientTowerMap T (α.app i).hom)
        (homologyFunctor D (ComplexShape.up ℤ) n)) := rfl

/-- The original Milnor row projection admits the native projective diagram lift. -/
def sequentialCochainMilnorCoefficientRowLift (Φ : I ⥤ (C ⥤+ D)) (n : ℤ)
    {P : I ⥤ D} [Projective P]
    (x : P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Φ n).X₃) :
    P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Φ n).X₂ :=
  ShortComplex.projectiveRightLift
    (sequentialCochainMilnorCoefficientRow_shortExact T s hs Φ n) x

/-- The lift retains the original coefficient diagram's right projection. -/
@[reassoc]
theorem sequentialCochainMilnorCoefficientRowLift_g (Φ : I ⥤ (C ⥤+ D)) (n : ℤ)
    {P : I ⥤ D} [Projective P]
    (x : P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Φ n).X₃) :
    sequentialCochainMilnorCoefficientRowLift T s hs Φ n x ≫
      (sequentialCochainMilnorCoefficientRow T s hs Φ n).g = x :=
  ShortComplex.projectiveRightLift_g _ _

/-- The actual projective lift discrepancy has its canonical left Milnor-diagram correction. -/
def sequentialCochainMilnorCoefficientRowLiftCorrection {Φ Ψ : I ⥤ (C ⥤+ D)}
    (α : Φ ⟶ Ψ) (n : ℤ) {P : I ⥤ D} [Projective P]
    (x : P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Φ n).X₃) :
    P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Ψ n).X₁ :=
  ShortComplex.projectiveRightLiftCorrection
    (sequentialCochainMilnorCoefficientRow_shortExact T s hs Φ n)
    (sequentialCochainMilnorCoefficientRow_shortExact T s hs Ψ n)
    (sequentialCochainMilnorCoefficientRowMap T s hs α n) x

/-- The original coefficient row's unique correction retains the actual chosen-lift defect. -/
@[reassoc]
theorem sequentialCochainMilnorCoefficientRowLiftCorrection_f
    {Φ Ψ : I ⥤ (C ⥤+ D)} (α : Φ ⟶ Ψ) (n : ℤ) {P : I ⥤ D} [Projective P]
    (x : P ⟶ (sequentialCochainMilnorCoefficientRow T s hs Φ n).X₃) :
    sequentialCochainMilnorCoefficientRowLiftCorrection T s hs α n x ≫
        (sequentialCochainMilnorCoefficientRow T s hs Ψ n).f =
      sequentialCochainMilnorCoefficientRowLift T s hs Ψ n
          (x ≫ (sequentialCochainMilnorCoefficientRowMap T s hs α n).τ₃) -
        sequentialCochainMilnorCoefficientRowLift T s hs Φ n x ≫
          (sequentialCochainMilnorCoefficientRowMap T s hs α n).τ₂ :=
  ShortComplex.projectiveRightLiftCorrection_f _ _ _ _

end HomologicalComplex
