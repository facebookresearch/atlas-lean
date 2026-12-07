/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesAlgebraCoefficientFunctor
public import MathlibExt.Algebra.Homology.ResolvedCoefficientHomologyDiagramFunctor
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Actual cyclic and Connes homology functors in both input variables

The existing resolved coefficient homology maps give algebra functors of
coefficient functors. Their actual cyclic-Connes comparison is natural in
both inputs. Native homotopy-category homology factors calibrate its forward
and reverse components to the original resolved homology maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.Researcher

variable (k : Type u) [CommRing k]
local notation "E" => ModuleCat.{max u v w} k
local notation "c" => ComplexShape.down ℕ

/-- The original resolved cyclic homology functor on actual algebra and
ground-coefficient maps. -/
def alternatingAlgebraHomologyFunctor (n : ℕ) :
    AlgCat.{v} k ⥤ (ModuleCat.{max u w} k ⥤ E) :=
  alternatingAlgebraFunctor k ⋙
    ResolvedCoefficientTensor.resolvedHomologyComplexFunctor k n

/-- The corresponding actual regular Connes homology functor. -/
def regularAlgebraHomologyFunctor (n : ℕ) :
    AlgCat.{v} k ⥤ (ModuleCat.{max u w} k ⥤ E) :=
  regularAlgebraFunctor k ⋙
    ResolvedCoefficientTensor.resolvedHomologyComplexFunctor k n

/-- The computed cyclic-Connes homology isomorphism, natural as an algebra
functor of coefficient functors. No model-output isomorphism is supplied. -/
def algebraCoefficientHomologyComparison (n : ℕ) :
    alternatingAlgebraHomologyFunctor.{u, v, w} k n ≅
      regularAlgebraHomologyFunctor.{u, v, w} k n :=
  NatIso.ofComponents (fun A => coefficientHomologyComparison.{u, v, w, v} k A n)
    (by
      intro A B g
      apply NatTrans.ext
      funext M
      have hn := CyclicConnes.resolvedComparison_naturality k A g.hom (𝟙 M) n
      simpa only [CyclicCoefficients.baseChange, ResolvedCoefficientTensor.baseChange,
        Functor.map_id, Category.id_comp, Category.comp_id,
        HomologicalComplex.homologyMap_id, ResolvedCoefficientTensor.complexMap] using hn)

/-- The actual component retains the original public resolved comparison,
with both original maps and the same coefficient resolution. -/
theorem algebraCoefficientHomologyComparison_app
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) (n : ℕ) :
    ((algebraCoefficientHomologyComparison.{u, v, w} k n).app A).app M =
      CyclicConnes.resolvedComparisonIso.{u, v, w, v} k A M n := rfl

/-- Native homology of the forward two-variable homotopy-category comparison
calibrates to the actual resolved cyclic-Connes homology map. -/
@[reassoc]
theorem algebraCoefficientHomologyComparison_forward_factor
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) (n : ℕ) :
    (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        ((alternatingAlgebraFunctor k).obj A) n).inv.app M ≫
      (HomotopyCategory.homologyFunctor E c n).map
        (((algebraCoefficientComparison.{u, v, w} k).hom.app A).app M) ≫
      (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        ((regularAlgebraFunctor k).obj A) n).hom.app M =
    (((algebraCoefficientHomologyComparison.{u, v, w} k n).hom.app A).app M) :=
  coefficientFunctorComparison_homology k A M n

/-- The same native factor calibration holds for the original reverse map,
rather than an assumed inverse on homology. -/
@[reassoc]
theorem algebraCoefficientHomologyComparison_reverse_factor
    (A : AlgCat.{v} k) (M : ModuleCat.{max u w} k) (n : ℕ) :
    (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        ((regularAlgebraFunctor k).obj A) n).inv.app M ≫
      (HomotopyCategory.homologyFunctor E c n).map
        (((algebraCoefficientComparison.{u, v, w} k).inv.app A).app M) ≫
      (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        ((alternatingAlgebraFunctor k).obj A) n).hom.app M =
    (((algebraCoefficientHomologyComparison.{u, v, w} k n).inv.app A).app M) :=
  ResolvedCoefficientTensor.homotopyComparison_homology_inverse_calibration k
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, v} k A) M n

/-- Uncurrying retains actual simultaneous algebra/coefficient homology maps
and both directions of the earned comparison. -/
def simultaneousHomologyComparison (n : ℕ) :
    Functor.uncurry.obj (alternatingAlgebraHomologyFunctor.{u, v, w} k n) ≅
      Functor.uncurry.obj (regularAlgebraHomologyFunctor.{u, v, w} k n) :=
  Functor.uncurry.mapIso (algebraCoefficientHomologyComparison.{u, v, w} k n)

end ModuleCat.Algebra.Homology.Hochschild.CyclicConnes.Researcher
