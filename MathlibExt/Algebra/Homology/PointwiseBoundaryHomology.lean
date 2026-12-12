/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.ExactCoefficientBoundaries
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public meta import Mathlib.Tactic.Ext

/-!
# Native homology and boundary objects of a nested complex

The outer homology or boundary object of a bicomplex is itself a complex.
Evaluation identifies it with the usual complex of row homology or row
boundaries. These comparisons preserve the actual differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u w₁ w₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι₁ : Type w₁} {ι₂ : Type w₂} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}

/-- The differential as a natural transformation between evaluation functors. -/
def evalDifferential (i j : ι₂) :
    HomologicalComplex.eval C c₂ i ⟶ HomologicalComplex.eval C c₂ j where
  app X := X.d i j
  naturality f := f.comm i j

def horizontalHomologyAsComplex (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) :
    HomologicalComplex C c₂ := B.flip.verticalHomologyComplexOfShapes p

def horizontalBoundariesAsComplex (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) :
    HomologicalComplex C c₂ :=
  ((HomologicalComplex.boundariesFunctor C c₁ p).mapHomologicalComplex c₂).obj B.flip

/-- Outer native homology and rowwise homology give canonically isomorphic complexes. -/
def homologyObjIso (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) :
    B.homology p ≅ horizontalHomologyAsComplex B p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (HomologicalComplex.ExactCoefficient.homologyIso B
      (HomologicalComplex.eval C c₂ i) p).symm)
    (fun i j _ => by
      let τ := evalDifferential (C := C) (c₂ := c₂) i j
      have h := HomologicalComplex.ExactCoefficient.homologyIso_natTrans B τ p
      change homologyMap (B.flip.d i j) p ≫
          (HomologicalComplex.ExactCoefficient.homologyIso B
            (HomologicalComplex.eval C c₂ j) p).hom =
        (HomologicalComplex.ExactCoefficient.homologyIso B
          (HomologicalComplex.eval C c₂ i) p).hom ≫ (B.homology p).d i j at h
      apply (cancel_epi (HomologicalComplex.ExactCoefficient.homologyIso B
        (HomologicalComplex.eval C c₂ i) p).hom).1
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])

@[simp]
theorem homologyObjIso_hom_f (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) (i : ι₂) :
    (homologyObjIso B p).hom.f i =
      (HomologicalComplex.ExactCoefficient.homologyIso B
        (HomologicalComplex.eval C c₂ i) p).inv := rfl

/-- Outer native boundaries and rowwise boundary kernels give isomorphic complexes. -/
def boundariesObjIso (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) :
    B.boundaries p ≅ horizontalBoundariesAsComplex B p :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (HomologicalComplex.ExactCoefficient.boundariesIso B
      (HomologicalComplex.eval C c₂ i) p).symm)
    (fun i j _ => by
      let τ := evalDifferential (C := C) (c₂ := c₂) i j
      have h := HomologicalComplex.ExactCoefficient.boundariesIso_natTrans B τ p
      change boundariesMap (B.flip.d i j) p ≫
          (HomologicalComplex.ExactCoefficient.boundariesIso B
            (HomologicalComplex.eval C c₂ j) p).hom =
        (HomologicalComplex.ExactCoefficient.boundariesIso B
          (HomologicalComplex.eval C c₂ i) p).hom ≫ (B.boundaries p).d i j at h
      apply (cancel_epi (HomologicalComplex.ExactCoefficient.boundariesIso B
        (HomologicalComplex.eval C c₂ i) p).hom).1
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])

@[simp]
theorem boundariesObjIso_hom_f (B : HomologicalComplex₂ C c₁ c₂) (p : ι₁) (i : ι₂) :
    (boundariesObjIso B p).hom.f i =
      (HomologicalComplex.ExactCoefficient.boundariesIso B
        (HomologicalComplex.eval C c₂ i) p).inv := rfl

end HomologicalComplex₂
