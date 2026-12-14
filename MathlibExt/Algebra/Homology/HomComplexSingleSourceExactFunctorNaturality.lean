/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSourceHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.ExactFunctorKernelHomologyNaturality

/-!
# Exact-functor images of the native single-source coordinate comparison

The existing native single-source Hom-complex coordinates commute with
the canonical homology comparison of an exact additive functor on their
cochain-module category. The functor acts on the actual native complexes
and their original coordinate isomorphism.

The resulting statement concerns these original functor images. It
requires neither a comparison with Hom complexes of functor images of
the source category nor a new cochain or cocycle functor-map constructor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v w uD vD

variable (R : Type w) [Ring R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] (U : C)
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : ModuleCat.{v} R ⥤ D) [Φ.Additive]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

local notation "S" => (HomologicalComplex.single C (.up ℤ) 0).obj U
local notation "Y" => ((linearCoyoneda R C).obj (Opposite.op U)).mapHomologicalComplex
  (.up ℤ)
local notation "T" => Φ.mapHomologicalComplex (.up ℤ)

local instance exactModuleCoefficientPreservesHomology : Φ.PreservesHomology :=
  (Functor.exact_tfae Φ).out 4 3 |>.mp ⟨inferInstance, inferInstance⟩

/-- The named native single-source coordinate isomorphism and the
actual exact-functor homology comparison form their original square. -/
theorem singleSourceHomComplexIso_exactFunctor_homology
    (A : CochainComplex C ℤ) (n : ℤ) :
    homologyMap (T.map (singleSourceHomComplexIso R U A).hom) n ≫
        (mapHomologyFunctorIso n Φ).hom.app (Y.obj A) =
      (mapHomologyFunctorIso n Φ).hom.app (linearHomComplex R S A) ≫
        Φ.map (homologyMap (singleSourceHomComplexIso R U A).hom n) :=
  (mapHomologyFunctorIso n Φ).hom.naturality (singleSourceHomComplexIso R U A).hom

/-- The same original coordinate isomorphism gives the inverse
comparison square, with no functor-exchange isomorphism as an input. -/
theorem singleSourceHomComplexIso_exactFunctor_homology_inv
    (A : CochainComplex C ℤ) (n : ℤ) :
    Φ.map (homologyMap (singleSourceHomComplexIso R U A).hom n) ≫
        (mapHomologyFunctorIso n Φ).inv.app (Y.obj A) =
      (mapHomologyFunctorIso n Φ).inv.app (linearHomComplex R S A) ≫
        homologyMap (T.map (singleSourceHomComplexIso R U A).hom) n :=
  (mapHomologyFunctorIso n Φ).inv.naturality (singleSourceHomComplexIso R U A).hom

end CochainComplex.HomComplex.Cochain
