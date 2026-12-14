/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexSingleSource
public import MathlibExt.CategoryTheory.Limits.Preserves.Shapes.KernelOfSection
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Native single-source Hom complexes and split coefficient-kernel homology

The existing linear single-source coordinates assemble into an isomorphism
from native `linearHomComplex` to the native linear-Coyoneda image of the
target complex. The isomorphism uses the original homogeneous differential.
Target maps and source single maps have their original native coordinates.

An actual section of a coefficient complex map then earns an isomorphism
from homology of the native single-source Hom complex of its kernel to the
kernel of the mapped Hom-term complex's homology map. This uses the native
additive Coyoneda functor, not exactness or projectivity of the source object.
It does not identify this homology with morphisms to target homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v w

variable (R : Type w) [Ring R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  (U : C)

local notation "S" => (HomologicalComplex.single C (.up ℤ) 0).obj U
local notation "Y" => ((linearCoyoneda R C).obj (Opposite.op U)).mapHomologicalComplex
  (.up ℤ)

/-- The original single-source coordinates identify the native Hom
complex with the existing linear-Coyoneda image of the target complex. -/
def singleSourceHomComplexIso (A : CochainComplex C ℤ) :
    linearHomComplex R S A ≅ Y.obj A :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (singleSourceHomLinearEquiv R U A n).toModuleIso)
    (by
      intro i j hij
      have hj : i + 1 = j := hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change singleSourceHomAddEquiv U A i z ≫ A.d i (i + 1) =
        singleSourceHomAddEquiv U A (i + 1) (HomComplex.δ i (i + 1) z)
      exact (singleSourceHomAddEquiv_δ U A i z).symm)

/-- The forward complex component is exactly the original coordinate. -/
theorem singleSourceHomComplexIso_hom_f (A : CochainComplex C ℤ) (n : ℤ)
    (z : Cochain S A n) :
    ((singleSourceHomComplexIso R U A).hom.f n).hom z =
      singleSourceHomAddEquiv U A n z := rfl

/-- The inverse component uses the original native single cochain. -/
theorem singleSourceHomComplexIso_inv_f (A : CochainComplex C ℤ) (n : ℤ)
    (f : U ⟶ A.X n) :
    ((singleSourceHomComplexIso R U A).inv.f n).hom f =
      (singleSourceHomAddEquiv U A n).symm f := rfl

/-- The actual native target-map component retains homogeneous
postcomposition in the original single-source coordinate. -/
theorem singleSourceHomComplexIso_target_component
    {A B : CochainComplex C ℤ} (φ : A ⟶ B) (n : ℤ) (z : Cochain S A n) :
    ((singleSourceHomComplexIso R U A).hom.f n ≫ (Y.map φ).f n).hom z =
      singleSourceHomAddEquiv U B n (z.comp (ofHom φ) (add_zero n)) := by
  change singleSourceHomAddEquiv U A n z ≫ φ.f n = _
  exact (singleSourceHomAddEquiv_comp_ofHom U φ n z).symm

/-- The native linear-Coyoneda source transformation retains the
original native single-map precomposition, with no new source functor. -/
theorem singleSourceHomComplexIso_source_component {V : C} (u : V ⟶ U)
    (A : CochainComplex C ℤ) (n : ℤ) (z : Cochain S A n) :
    ((singleSourceHomComplexIso R U A).hom.f n ≫
      ((((linearCoyoneda R C).map u.op).mapHomologicalComplex (.up ℤ)).app A).f n).hom z =
        singleSourceHomAddEquiv V A n
          ((ofHom ((HomologicalComplex.single C (.up ℤ) 0).map u)).comp z (zero_add n)) := by
  change u ≫ singleSourceHomAddEquiv U A n z = _
  exact (singleSourceHomAddEquiv_ofHom_comp u A n z).symm

/-- An actual section earns the native single-source kernel-homology
comparison through the original mapped Hom-term complex map. -/
def singleSourceKernelHomologyIsoOfSection
    {A B : CochainComplex C ℤ} (ε : A ⟶ B) (σ : B ⟶ A)
    (hσ : σ ≫ ε = 𝟙 B) (n : ℤ) :
    (linearHomComplex R S (kernel ε)).homology n ≅
      kernel (homologyMap (Y.map ε) n) :=
  (homologyFunctor (ModuleCat.{v} R) (.up ℤ) n).mapIso
      (singleSourceHomComplexIso R U (kernel ε)) ≪≫
    kernelIsoOfSection (Y ⋙ homologyFunctor (ModuleCat.{v} R) (.up ℤ) n) ε σ hσ

/-- Its original inclusion reader is the native homology map of the
coordinate isomorphism followed by the original Coyoneda-image inclusion. -/
@[reassoc]
theorem singleSourceKernelHomologyIsoOfSection_hom_ι
    {A B : CochainComplex C ℤ} (ε : A ⟶ B) (σ : B ⟶ A)
    (hσ : σ ≫ ε = 𝟙 B) (n : ℤ) :
    (singleSourceKernelHomologyIsoOfSection R U ε σ hσ n).hom ≫
        kernel.ι (homologyMap (Y.map ε) n) =
      homologyMap (singleSourceHomComplexIso R U (kernel ε)).hom n ≫
        homologyMap (Y.map (kernel.ι ε)) n := by
  change (homologyMap (singleSourceHomComplexIso R U (kernel ε)).hom n ≫
      (kernelIsoOfSection (Y ⋙ homologyFunctor (ModuleCat.{v} R) (.up ℤ) n)
        ε σ hσ).hom) ≫ kernel.ι (homologyMap (Y.map ε) n) = _
  rw [Category.assoc, kernelIsoOfSection_hom_ι]

end CochainComplex.HomComplex.Cochain
