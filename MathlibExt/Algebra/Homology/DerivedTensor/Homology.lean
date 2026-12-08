/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModelComparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Homology of K-flat tensor computations

Applying native derived-category homology to a constructed K-flat computation gives the
actual homology of K ⊗ N[0]. The comparison retains the integer cohomological degree;
homological Tor degree i corresponds to cohomological degree -i.

Both coefficient maps and actual compatible maps of K-flat presentations commute with this
homology comparison. These equations follow from the computation's naturality and the native
factorization of homology through DerivedCategory.Q.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
variable (P : KFlatReplacement R)

/-- Homology in the stated integer degree of the constructed module tensor model. -/
def tensorHomology (n : ℤ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := P.derivedTensorModules.obj M ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) n
  map f := whiskerRight (P.derivedTensorModules.map f)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)
  map_id M := by simp
  map_comp f g := by simp [Functor.map_comp]

/-- Actual cochain homology of a supplied complex tensored
with coefficient modules in degree zero. -/
abbrev computedHomologyFunctor (K : Complex R) (n : ℤ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  moduleComplex (R := R) ⋙ (curriedTensor (Complex R)).obj K ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n

/-- A supplied actual K-flat quasi-isomorphism computes the tensor model's homology by the
actual homology object of the native tensor total complex. -/
def homologyComputationIso {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (N : ModuleCat.{u} R) (n : ℤ) :
    ((P.tensorHomology n).obj M).obj N ≅
      (K ⊗ (moduleComplex (R := R)).obj N).homology n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso (P.computationIso q N) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app
      (K ⊗ (moduleComplex (R := R)).obj N)

/-- The homology comparison is the image of the actual computation map followed by native
homology factorization; it introduces no separate class selector. -/
theorem homologyComputationIso_hom {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (N : ModuleCat.{u} R) (n : ℤ) :
    (P.homologyComputationIso q N n).hom =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
        (P.computationIso q N).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.app
        (K ⊗ (moduleComplex (R := R)).obj N) := rfl

/-- Coefficient-module maps commute with the actual homology computation map. -/
theorem homologyComputationIso_coefficient_naturality
    {M N N' : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (g : N ⟶ N') (n : ℤ) :
    ((P.tensorHomology n).obj M).map g ≫ (P.homologyComputationIso q N' n).hom =
      (P.homologyComputationIso q N n).hom ≫
        HomologicalComplex.homologyMap (K ◁ (moduleComplex (R := R)).map g) n := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      ((P.derivedTensorModules.obj M).map g) ≫ _ = _
  rw [homologyComputationIso_hom, homologyComputationIso_hom,
    ← Category.assoc, ← Functor.map_comp, computationIso_coefficient_naturality,
    Functor.map_comp, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality, ← Category.assoc]

/-- A compatible map of actual K-flat presentations commutes with tensor homology. -/
theorem homologyComputationIso_object_naturality
    {M M' : ModuleCat.{u} R} {K K' : Complex R} [IsKFlat K] [IsKFlat K']
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (q' : K' ⟶ (moduleComplex (R := R)).obj M') [QuasiIso q']
    (f : M ⟶ M') (c : K ⟶ K')
    (h : q ≫ (moduleComplex (R := R)).map f = c ≫ q')
    (N : ModuleCat.{u} R) (n : ℤ) :
    ((P.tensorHomology n).map f).app N ≫ (P.homologyComputationIso q' N n).hom =
      (P.homologyComputationIso q N n).hom ≫
        HomologicalComplex.homologyMap (c ▷ (moduleComplex (R := R)).obj N) n := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      ((P.derivedTensorModules.map f).app N) ≫ _ = _
  rw [homologyComputationIso_hom, homologyComputationIso_hom,
    ← Category.assoc, ← Functor.map_comp,
    computationIso_object_naturality P q q' f c h N,
    Functor.map_comp, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality, ← Category.assoc]

/-- The complete homology coefficient functors are naturally isomorphic under a supplied
actual K-flat quasi-isomorphism. -/
def homologyComputationNatIso {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q] (n : ℤ) :
    (P.tensorHomology n).obj M ≅ computedHomologyFunctor K n :=
  NatIso.ofComponents (fun N => P.homologyComputationIso q N n)
    (fun {N N'} g => P.homologyComputationIso_coefficient_naturality q g n)

/-- Evaluation of the natural homology comparison retains the original computation component. -/
theorem homologyComputationNatIso_hom_app
    {M : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (N : ModuleCat.{u} R) (n : ℤ) :
    (P.homologyComputationNatIso q n).hom.app N =
      (P.homologyComputationIso q N n).hom := rfl

/-- The inverse homology computation respects every coefficient map. -/
theorem homologyComputationIso_inv_coefficient_naturality
    {M N N' : ModuleCat.{u} R} {K : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (g : N ⟶ N') (n : ℤ) :
    HomologicalComplex.homologyMap (K ◁ (moduleComplex (R := R)).map g) n ≫
        (P.homologyComputationIso q N' n).inv =
      (P.homologyComputationIso q N n).inv ≫ ((P.tensorHomology n).obj M).map g :=
  (P.homologyComputationNatIso q n).inv.naturality g

/-- A supplied K-flat presentation in the second argument computes native cochain homology
by M[0] ⊗ L, at the stated integer degree. -/
def rightHomologyComputationIso {N : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (M : ModuleCat.{u} R) (n : ℤ) :
    ((P.tensorHomology n).obj M).obj N ≅
      ((moduleComplex (R := R)).obj M ⊗ L).homology n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso (P.rightComputationIso r M) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app
      ((moduleComplex (R := R)).obj M ⊗ L)

/-- The right-hand homology comparison retains the actual computed derived map. -/
theorem rightHomologyComputationIso_hom
    {N : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (M : ModuleCat.{u} R) (n : ℤ) :
    (P.rightHomologyComputationIso r M n).hom =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
        (P.rightComputationIso r M).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.app
        ((moduleComplex (R := R)).obj M ⊗ L) := rfl

/-- Right-hand tensor homology computation is natural in arbitrary first-argument module maps. -/
theorem rightHomologyComputationIso_object_naturality
    {N M M' : ModuleCat.{u} R} {L : Complex R} [IsKFlat L]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (f : M ⟶ M') (n : ℤ) :
    ((P.tensorHomology n).map f).app N ≫ (P.rightHomologyComputationIso r M' n).hom =
      (P.rightHomologyComputationIso r M n).hom ≫
        HomologicalComplex.homologyMap ((moduleComplex (R := R)).map f ▷ L) n := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      ((P.derivedTensorModules.map f).app N) ≫ _ = _
  rw [rightHomologyComputationIso_hom, rightHomologyComputationIso_hom,
    ← Category.assoc, ← Functor.map_comp, rightComputationIso_object_naturality,
    Functor.map_comp, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality, ← Category.assoc]

/-- Right-hand homology computation respects an actual compatible map of its supplied
K-flat coefficient presentations. -/
theorem rightHomologyComputationIso_coefficient_naturality
    {N N' : ModuleCat.{u} R} {L L' : Complex R} [IsKFlat L] [IsKFlat L']
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r]
    (r' : L' ⟶ (moduleComplex (R := R)).obj N') [QuasiIso r']
    (g : N ⟶ N') (d : L ⟶ L')
    (h : r ≫ (moduleComplex (R := R)).map g = d ≫ r')
    (M : ModuleCat.{u} R) (n : ℤ) :
    ((P.tensorHomology n).obj M).map g ≫ (P.rightHomologyComputationIso r' M n).hom =
      (P.rightHomologyComputationIso r M n).hom ≫
        HomologicalComplex.homologyMap ((moduleComplex (R := R)).obj M ◁ d) n := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      ((P.derivedTensorModules.obj M).map g) ≫ _ = _
  rw [rightHomologyComputationIso_hom, rightHomologyComputationIso_hom,
    ← Category.assoc, ← Functor.map_comp,
    rightComputationIso_coefficient_naturality P r r' g d h M,
    Functor.map_comp, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality, ← Category.assoc]

/-- A supplied coefficient complex may also be used in the homology computation once the
first presentation is K-flat; this requires only its actual quasi-isomorphism. -/
def homologyComputationIsoWithCoefficientComplex
    {M N : ModuleCat.{u} R} {K L : Complex R} [IsKFlat K]
    (q : K ⟶ (moduleComplex (R := R)).obj M) [QuasiIso q]
    (r : L ⟶ (moduleComplex (R := R)).obj N) [QuasiIso r] (n : ℤ) :
    ((P.tensorHomology n).obj M).obj N ≅ (K ⊗ L).homology n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso
    (P.computationIsoWithCoefficientComplex q r) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app (K ⊗ L)

/-- Actual replacement models also give naturally isomorphic tensor-homology bifunctors. -/
def modelHomologyComparisonNatIso (T : KFlatReplacement R) (n : ℤ) :
    P.tensorHomology n ≅ T.tensorHomology n :=
  NatIso.ofComponents
    (fun M => isoWhiskerRight ((P.modelComparisonNatIso T).app M)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n))
    (fun {M M'} f => by
      ext N
      simpa only [Functor.map_comp] using
        congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          (P.modelComparisonIso_object_naturality T f N))

end ModuleCat.DerivedTensor.KFlatReplacement
