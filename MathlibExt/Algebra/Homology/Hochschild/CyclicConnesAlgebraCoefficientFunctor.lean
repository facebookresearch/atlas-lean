/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesResearcherFunctor
public import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Tactic

/-!
# Algebra and coefficient functors of the two actual cyclic models

The native alternating and regular Connes algebra maps give functors from
algebras to coefficient functors in the homotopy category. The actual computed
comparison is a natural isomorphism in both variables. Its inverse uses the
actual reverse comparison map, so both directions preserve algebra and
coefficient changes without a supplied model-output isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex HomologicalComplex₂

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.Researcher

variable (k : Type u) [CommRing k]
local notation "C" => ModuleCat.{max u v} k
local notation "E" => ModuleCat.{max u v w} k
local notation "c" => ComplexShape.down ℕ

/-- The actual native lifted alternating model as an algebra functor. -/
def alternatingAlgebraFunctor : AlgCat.{v} k ⥤ ChainComplex C ℕ where
  obj A := CyclicCoefficients.cyclicModel.{v} k A
  map f := CyclicCoefficients.algebraMap k f.hom
  map_id A := by
    dsimp only [CyclicCoefficients.algebraMap]
    rw [NonUnital.cyclicBicomplexMap_id, total.map_id]
  map_comp f g := by
    dsimp only [CyclicCoefficients.algebraMap]
    rw [NonUnital.cyclicBicomplexMap_comp, total.map_comp]

/-- The original regular mixed model, with its actual unital word maps. -/
def regularMixedBaseAlgebraFunctor : AlgCat.{v} k ⥤ MixedComplex C where
  obj A := CyclicConnes.regularMixed k A
  map f := CyclicConnes.regularAlgebraMap k f.hom
  map_id A := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.Hom.ext
    funext n
    change ModuleCat.ofHom (TensorPower.consLevelMap (AlgHom.id k A).toLinearMap n) = 𝟙 _
    rw [AlgHom.toLinearMap_id, TensorPower.consLevelMap_id]
    rfl
  map_comp f g := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    change TensorPower.consLevelMap (g.hom.toLinearMap.comp f.hom.toLinearMap) n =
      (TensorPower.consLevelMap g.hom.toLinearMap n).comp
        (TensorPower.consLevelMap f.hom.toLinearMap n)
    exact (TensorPower.consLevelMap_comp f.hom.toLinearMap g.hom.toLinearMap n).symm

/-- The native carrier lift of the same regular algebra functor. -/
def regularMixedAlgebraFunctor : AlgCat.{v} k ⥤ MixedComplex C :=
  regularMixedBaseAlgebraFunctor k ⋙
    (ModuleCat.uliftFunctor.{v, max u v} k).mapMixedComplex

/-- The original alternating bicomplex, descended along the actual fully
faithful carrier lift and functorial in unital algebra maps. -/
def alternatingBicomplexAlgebraFunctor :
    AlgCat.{v} k ⥤ HomologicalComplex₂ C c c where
  obj A := NonUnital.cyclicBicomplex k A
  map f := CyclicConnes.alternatingBicomplexMap k f.hom
  map_id A := by
    let U := ((ModuleCat.uliftFunctor.{v, max u v} k).mapHomologicalComplex c).
      mapHomologicalComplex c
    apply U.map_injective
    change U.map (U.preimage (NonUnital.cyclicBicomplexMap
      (AlgHom.id k A).toNonUnitalAlgHom)) = U.map (𝟙 _)
    rw [U.map_preimage, U.map_id]
    exact NonUnital.cyclicBicomplexMap_id
  map_comp f g := by
    let U := ((ModuleCat.uliftFunctor.{v, max u v} k).mapHomologicalComplex c).
      mapHomologicalComplex c
    apply U.map_injective
    change U.map (U.preimage (NonUnital.cyclicBicomplexMap
      (g.hom.comp f.hom).toNonUnitalAlgHom)) =
      U.map (U.preimage (NonUnital.cyclicBicomplexMap f.hom.toNonUnitalAlgHom) ≫
        U.preimage (NonUnital.cyclicBicomplexMap g.hom.toNonUnitalAlgHom))
    rw [U.map_preimage, U.map_comp, U.map_preimage, U.map_preimage]
    exact NonUnital.cyclicBicomplexMap_comp _ _

/-- The actual regular Connes total as an algebra functor. -/
def regularAlgebraFunctor : AlgCat.{v} k ⥤ ChainComplex C ℕ :=
  regularMixedAlgebraFunctor k ⋙ MixedComplex.connesTotalFunctor

/-- The original resolved cyclic model is a genuine functor in both algebra
and ground coefficient, using the native homotopy-category coefficient functor. -/
def alternatingAlgebraCoefficientFunctor :
    AlgCat.{v} k ⥤ (ModuleCat.{max u w} k ⥤ HomotopyCategory E c) where
  obj A := ResolvedCoefficientTensor.homotopyFunctor k ((alternatingAlgebraFunctor k).obj A)
  map f := ResolvedCoefficientTensor.homotopyTransformation k
    ((alternatingAlgebraFunctor k).map f)
  map_id A := by rw [Functor.map_id, ResolvedCoefficientTensor.homotopyTransformation_id]
  map_comp f g := by
    rw [Functor.map_comp, ResolvedCoefficientTensor.homotopyTransformation_comp]

/-- The corresponding actual regular Connes coefficient bifunctor. -/
def regularAlgebraCoefficientFunctor :
    AlgCat.{v} k ⥤ (ModuleCat.{max u w} k ⥤ HomotopyCategory E c) where
  obj A := ResolvedCoefficientTensor.homotopyFunctor k ((regularAlgebraFunctor k).obj A)
  map f := ResolvedCoefficientTensor.homotopyTransformation k
    ((regularAlgebraFunctor k).map f)
  map_id A := by rw [Functor.map_id, ResolvedCoefficientTensor.homotopyTransformation_id]
  map_comp f g := by
    rw [Functor.map_comp, ResolvedCoefficientTensor.homotopyTransformation_comp]

/-- The actual cyclic-Connes coefficient comparison is natural as an algebra
functor isomorphism; its two maps are the existing forward and reverse maps. -/
def algebraCoefficientComparison :
    alternatingAlgebraCoefficientFunctor.{u, v, w} k ≅
      regularAlgebraCoefficientFunctor.{u, v, w} k :=
  NatIso.ofComponents
    (fun A => coefficientFunctorComparison.{u, v, w, v} k A)
    (by
      intro A B f
      apply NatTrans.ext
      funext M
      have h := coefficientFunctorComparison_baseChange k A f.hom (𝟙 M)
      simpa only [ResolvedCoefficientTensor.homotopyBaseChange,
        Functor.map_id, Category.id_comp, Category.comp_id,
        alternatingAlgebraCoefficientFunctor, regularAlgebraCoefficientFunctor,
        alternatingAlgebraFunctor, regularAlgebraFunctor, regularMixedAlgebraFunctor] using h)

/-- The forward comparison preserves actual algebra maps as a functor-level square. -/
@[reassoc]
theorem algebraCoefficientComparison_hom_naturality
    {A B : AlgCat.{v} k} (f : A ⟶ B) :
    (alternatingAlgebraCoefficientFunctor.{u, v, w} k).map f ≫
        (algebraCoefficientComparison.{u, v, w} k).hom.app B =
      (algebraCoefficientComparison.{u, v, w} k).hom.app A ≫
        (regularAlgebraCoefficientFunctor.{u, v, w} k).map f :=
  (algebraCoefficientComparison.{u, v, w} k).hom.naturality f

/-- The reverse comparison preserves the same algebra maps, through its actual inverse. -/
@[reassoc]
theorem algebraCoefficientComparison_inv_naturality
    {A B : AlgCat.{v} k} (f : A ⟶ B) :
    (regularAlgebraCoefficientFunctor.{u, v, w} k).map f ≫
        (algebraCoefficientComparison.{u, v, w} k).inv.app B =
      (algebraCoefficientComparison.{u, v, w} k).inv.app A ≫
        (alternatingAlgebraCoefficientFunctor.{u, v, w} k).map f :=
  (algebraCoefficientComparison.{u, v, w} k).inv.naturality f

/-- The reverse coefficient map is represented by the constructed reverse
cyclic-Connes chain map on the chosen native coefficient resolution. -/
theorem algebraCoefficientComparison_inv_app
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) :
    ((algebraCoefficientComparison.{u, v, w} k).inv.app A).app M =
      (ResolvedCoefficientTensor.homotopyTransformation k
        (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, v} k A).inv).app M := rfl

end ModuleCat.Algebra.Hochschild.CyclicConnes.Researcher
