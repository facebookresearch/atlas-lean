/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainShortExact
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Homology of countable products of sequential cochain complexes

Exact countable products commute with the native homology of integer
cochain complexes. The comparison is obtained by applying the exact
discrete-limit functor to the original cochain diagram. Native pointwise
limits compare that product with the chosen product of complexes.

Every product projection is retained. Consequently the original cochain
Roos difference becomes the identity-minus-shift difference of the actual
homology tower. No homology comparison or vanishing is an input hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C]

/-- The original tower objects, regarded as a discrete diagram of complexes. -/
abbrev sequentialCochainDiscreteDiagram (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    Discrete ℕ ⥤ CochainComplex C ℤ :=
  Discrete.functor (fun n : ℕ => T.obj (op n))

/-- The original cochain diagram in the category of discrete diagrams.
Its differentials are the original differentials at every tower object. -/
def sequentialCochainDiagramComplex (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    CochainComplex (Discrete ℕ ⥤ C) ℤ where
  X i := sequentialCochainDiscreteDiagram T ⋙
    HomologicalComplex.eval C (ComplexShape.up ℤ) i
  d i j := { app n := (T.obj (op n.as)).d i j }
  shape i j h := by
    ext n
    exact (T.obj (op n.as)).shape i j h
  d_comp_d' i j k _ _ := by
    ext n
    exact (T.obj (op n.as)).d_comp_d i j k

/-- The native pointwise product cone of the original complexes. -/
abbrev sequentialCochainPointwiseProductCone (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :=
  HomologicalComplex.coneOfHasLimitEval (sequentialCochainDiscreteDiagram T)

/-- The pointwise product is the native limit point of this cone. -/
abbrev sequentialCochainPointwiseProduct (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    CochainComplex C ℤ :=
  (sequentialCochainPointwiseProductCone T).pt

/-- Native pointwise limits prove that the original product cone is limiting. -/
def sequentialCochainPointwiseProductIsLimit (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    IsLimit (sequentialCochainPointwiseProductCone T) :=
  HomologicalComplex.isLimitConeOfHasLimitEval (sequentialCochainDiscreteDiagram T)

/-- The original nth pointwise product projection. -/
abbrev sequentialCochainPointwiseProjection
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    sequentialCochainPointwiseProduct T ⟶ T.obj (op n) :=
  (sequentialCochainPointwiseProductCone T).π.app (Discrete.mk n)

/-- The native chosen product compares with the actual pointwise product. -/
def sequentialCochainProductPointwiseIso (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) :
    sequentialProduct T ≅ sequentialCochainPointwiseProduct T :=
  limit.isoLimitCone
    ⟨sequentialCochainPointwiseProductCone T, sequentialCochainPointwiseProductIsLimit T⟩

/-- The comparison retains each original product-of-complexes projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainProductPointwiseIso_hom_projection
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℕ) :
    (sequentialCochainProductPointwiseIso T).hom ≫
        sequentialCochainPointwiseProjection T n =
      Pi.π (fun n : ℕ => T.obj (op n)) n :=
  limit.isoLimitCone_hom_π
    ⟨sequentialCochainPointwiseProductCone T, sequentialCochainPointwiseProductIsLimit T⟩
    (Discrete.mk n)

/-- A projection of the native discrete-limit functor to an original object. -/
def sequentialDiscreteLimitProjection (n : Discrete ℕ) :
    (lim (J := Discrete ℕ) (C := C)) ⟶ (evaluation (Discrete ℕ) C).obj n where
  app F := limit.π F n
  naturality f := limMap_π f n

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local instance sequentialDiscreteLimitPreservesHomology :
    (lim (J := Discrete ℕ) (C := C)).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

local instance sequentialDiscreteEvaluationPreservesHomology (n : Discrete ℕ) :
    ((evaluation (Discrete ℕ) C).obj n).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The actual homology tower of the original cochain tower. -/
abbrev sequentialCochainHomologyTower (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    ℕᵒᵖ ⥤ C :=
  T ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i

/-- Evaluation of the original diagram homology gives precisely the
native homology of each original tower object. -/
def sequentialCochainDiagramHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialCochainDiagramComplex T).homology i ≅
      Discrete.functor (fun n : ℕ => (T.obj (op n)).homology i) :=
  Discrete.natIso (fun n =>
    (ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
      ((evaluation (Discrete ℕ) C).obj n)).symm)

/-- The actual component of the diagram-homology comparison is the
inverse of the native evaluation-homology comparison. -/
@[simp]
theorem sequentialCochainDiagramHomologyIso_hom_app
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : Discrete ℕ) :
    (sequentialCochainDiagramHomologyIso T i).hom.app n =
      (ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
        ((evaluation (Discrete ℕ) C).obj n)).inv := rfl

/-- Exact countable products compare the homology of the native
pointwise product with the product of original homology objects. -/
def sequentialCochainPointwiseHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialCochainPointwiseProduct T).homology i ≅
      sequentialProduct (sequentialCochainHomologyTower T i) :=
  ShortComplex.mapHomologyIso ((sequentialCochainDiagramComplex T).sc i)
      (lim (J := Discrete ℕ) (C := C)) ≪≫
    (lim (J := Discrete ℕ) (C := C)).mapIso (sequentialCochainDiagramHomologyIso T i)

/-- The exact-product homology comparison retains the original nth
projection, as a native homology map. -/
@[reassoc (attr := simp)]
theorem sequentialCochainPointwiseHomologyIso_hom_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (sequentialCochainPointwiseHomologyIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (op n)).homology i) n =
      HomologicalComplex.homologyMap (sequentialCochainPointwiseProjection T n) i := by
  let S := (sequentialCochainDiagramComplex T).sc i
  calc
    _ = (S.mapHomologyIso (lim (J := Discrete ℕ) (C := C))).hom ≫
        (sequentialDiscreteLimitProjection (C := C) (Discrete.mk n)).app S.homology ≫
        (S.mapHomologyIso ((evaluation (Discrete ℕ) C).obj (Discrete.mk n))).inv := by
      simp only [sequentialCochainPointwiseHomologyIso, Iso.trans_hom,
        Functor.mapIso_hom, Category.assoc, limMap_π,
        sequentialCochainDiagramHomologyIso_hom_app]
    _ = _ :=
      (ShortComplex.homologyMap_mapNatTrans S
        (sequentialDiscreteLimitProjection (C := C) (Discrete.mk n))).symm

/-- The native chosen product has the same canonical homology-product
comparison, through the original pointwise limiting cone. -/
def sequentialCochainProductHomologyIso
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    (sequentialProduct T).homology i ≅
      sequentialProduct (sequentialCochainHomologyTower T i) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).mapIso
      (sequentialCochainProductPointwiseIso T) ≪≫
    sequentialCochainPointwiseHomologyIso T i

/-- The chosen-product comparison retains every original homology projection. -/
@[reassoc (attr := simp)]
theorem sequentialCochainProductHomologyIso_hom_π
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) (n : ℕ) :
    (sequentialCochainProductHomologyIso T i).hom ≫
        Pi.π (fun n : ℕ => (T.obj (op n)).homology i) n =
      HomologicalComplex.homologyMap (Pi.π (fun n : ℕ => T.obj (op n)) n) i := by
  simp only [sequentialCochainProductHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, sequentialCochainPointwiseHomologyIso_hom_π,
    ← HomologicalComplex.homologyMap_comp,
    sequentialCochainProductPointwiseIso_hom_projection]

/-- Homology of the original cochain difference is the literal Roos
difference of the actual homology tower. -/
theorem sequentialCochainProductHomologyIso_difference
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (i : ℤ) :
    HomologicalComplex.homologyMap (sequentialDifference T) i ≫
        (sequentialCochainProductHomologyIso T i).hom =
      (sequentialCochainProductHomologyIso T i).hom ≫
        sequentialDifference (sequentialCochainHomologyTower T i) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialDifference_π,
    Preadditive.comp_sub, sequentialCochainProductHomologyIso_hom_π,
    sequentialCochainProductHomologyIso_hom_π_assoc, Functor.comp_map]
  rw [← HomologicalComplex.homologyMap_comp, sequentialDifference_π]
  simpa only [HomologicalComplex.homologyMap_comp] using
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i).map_sub
      (Pi.π (fun n : ℕ => T.obj (op n)) n)
      (Pi.π (fun n : ℕ => T.obj (op n)) (n + 1) ≫
        T.map (homOfLE (Nat.le_succ n)).op)

/-- The original product-homology comparison is natural in arbitrary
maps of the original towers. -/
@[reassoc]
theorem sequentialCochainProductHomologyIso_naturality
    {T U : ℕᵒᵖ ⥤ CochainComplex C ℤ} (α : T ⟶ U) (i : ℤ) :
    HomologicalComplex.homologyMap (sequentialProductMap α) i ≫
        (sequentialCochainProductHomologyIso U i).hom =
      (sequentialCochainProductHomologyIso T i).hom ≫
        sequentialProductMap
          (Functor.whiskerRight α (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i)) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialProductMap_π,
    sequentialCochainProductHomologyIso_hom_π,
    sequentialCochainProductHomologyIso_hom_π_assoc, Functor.whiskerRight_app]
  rw [← HomologicalComplex.homologyMap_comp, sequentialProductMap_π,
    HomologicalComplex.homologyMap_comp]

end ExactProducts

end HomologicalComplex
