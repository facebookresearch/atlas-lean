/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolvedCoefficientHomotopyFunctor
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientComparison

/-!
# Native cyclic-Connes coefficient functors

The actual lifted cyclic-Connes maps and homotopies supply a natural
isomorphism of native homotopy-category coefficient functors. Native homology
factors identify its components with the existing actual cyclic-versus-Connes
homology comparisons. Unital algebra maps and arbitrary ground coefficient
maps preserve the same functor comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w z

namespace ModuleCat.Algebra.Hochschild.CyclicConnes.Researcher

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "E" => ModuleCat.{max u v w z} k
local notation "c" => ComplexShape.down ℕ

/-- The actual original resolved cyclic model as a coefficient functor
to the native homotopy category. -/
def alternatingFunctor :
    ModuleCat.{max u w} k ⥤ HomotopyCategory E c :=
  ResolvedCoefficientTensor.homotopyFunctor k (CyclicCoefficients.cyclicModel.{z} k A)

/-- The actual resolved regular Connes model in the same native category. -/
def regularFunctor :
    ModuleCat.{max u w} k ⥤ HomotopyCategory E c :=
  ResolvedCoefficientTensor.homotopyFunctor k
    (CyclicConnes.liftedRegularTotal.{u, v, z} k A)

/-- The frozen actual chain maps and homotopies earn the coefficient-functor
isomorphism; no model outcome equivalence is supplied. -/
def coefficientFunctorComparison : alternatingFunctor.{u, v, w, z} k A ≅
    regularFunctor.{u, v, w, z} k A :=
  ResolvedCoefficientTensor.homotopyFunctorComparison k
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, z} k A)

/-- The native homology factors give the corresponding natural comparison
of the existing actual cyclic coefficient homology functors. -/
def coefficientHomologyComparison (n : ℕ) :
    ResolvedCoefficientTensor.homologyFunctor k
        (CyclicCoefficients.cyclicModel.{z} k A) n ≅
      ResolvedCoefficientTensor.homologyFunctor k
        (CyclicConnes.liftedRegularTotal.{u, v, z} k A) n :=
  ResolvedCoefficientTensor.complexHomologyNatIso k
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, z} k A) n

/-- The homology component is exactly the existing computed cyclic-versus-
mixed homology comparison on the actual coefficient resolution. -/
theorem coefficientHomologyComparison_app (M : ModuleCat.{max u w} k) (n : ℕ) :
    (coefficientHomologyComparison.{u, v, w, z} k A n).app M =
      CyclicConnes.resolvedComparisonIso.{u, v, w, z} k A M n := rfl

/-- Native homology of the homotopy-category functor comparison reproduces
the actual current comparison, including its literal forward map. -/
@[reassoc]
theorem coefficientFunctorComparison_homology (M : ModuleCat.{max u w} k) (n : ℕ) :
    (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        (CyclicCoefficients.cyclicModel.{z} k A) n).inv.app M ≫
      (HomotopyCategory.homologyFunctor E c n).map
        ((coefficientFunctorComparison.{u, v, w, z} k A).hom.app M) ≫
      (ResolvedCoefficientTensor.homotopyFunctorHomologyIso k
        (CyclicConnes.liftedRegularTotal.{u, v, z} k A) n).hom.app M =
    (CyclicConnes.resolvedComparisonIso.{u, v, w, z} k A M n).hom :=
  ResolvedCoefficientTensor.homotopyComparison_homology_calibration k
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, z} k A) M n

/-- Actual algebra and coefficient maps give the same comparison square in
the native homotopy category, before taking any homology. -/
@[reassoc]
theorem coefficientFunctorComparison_baseChange
    {B : Type v} [Ring B] [Algebra k B] (g : A →ₐ[k] B)
    {M N : ModuleCat.{max u w} k} (f : M ⟶ N) :
    ResolvedCoefficientTensor.homotopyBaseChange k
        (CyclicCoefficients.algebraMap k g) f ≫
      (coefficientFunctorComparison.{u, v, w, v} k B).hom.app N =
    (coefficientFunctorComparison.{u, v, w, v} k A).hom.app M ≫
      ResolvedCoefficientTensor.homotopyBaseChange k
        (CyclicConnes.liftedRegularTotalMap.{u, v, v} k A g) f :=
  ResolvedCoefficientTensor.homotopyFunctorComparison_baseChange k
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, v} k A)
    (CyclicConnes.liftedComparisonHomotopyEquiv.{u, v, v} k B)
    (CyclicCoefficients.algebraMap k g)
    (CyclicConnes.liftedRegularTotalMap.{u, v, v} k A g)
    (CyclicConnes.liftedProjection_naturality k A g) f

end ModuleCat.Algebra.Hochschild.CyclicConnes.Researcher
