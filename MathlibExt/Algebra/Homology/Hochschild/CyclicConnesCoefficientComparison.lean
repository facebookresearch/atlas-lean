/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesNaturality
public import MathlibExt.Algebra.Homology.Hochschild.CyclicDerivedGroundCoefficients
public import MathlibExt.Algebra.Homology.ResolvedCoefficientComplexComparison
public import MathlibExt.Algebra.Homology.ResolvedCoefficientOrdinaryTensor
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesFunctorComparison
public import MathlibExt.Algebra.Homology.MixedComplex.Coefficients
public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveFlatTargetTensor
import Mathlib.Tactic

/-!
# Actual cyclic-model comparison with ground coefficients

Native carrier lifting and its finite-total comparison identify the original
alternating model with the corresponding lifted regular Connes model through
the constructed chain homotopy equivalence. Tensoring a native coefficient
resolution preserves that homotopy equivalence for arbitrary ground modules.

Ordinary coefficient tensoring also preserves it, through the actual canonical
Connes functor comparison. No flatness of the algebra or coefficient and no
supplied model-output isomorphism are used for these comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v w z

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ

/-- The regular mixed model after the exact native carrier lift. -/
def liftedRegularMixed : MixedComplex (ModuleCat.{max u v z} k) :=
  (ModuleCat.uliftFunctor.{z, max u v} k).mapMixedComplex.obj (regularMixed k A)

/-- The corresponding actual lifted regular Connes total. -/
abbrev liftedRegularTotal : ChainComplex (ModuleCat.{max u v z} k) ℕ :=
  (liftedRegularMixed.{u, v, z} k A).connesTotal

/-- The original public alternating cyclic model is homotopy equivalent to
the actual lifted regular model, through two earned native functor comparisons. -/
def liftedComparisonHomotopyEquiv :
    HomotopyEquiv (CyclicCoefficients.cyclicModel.{z} k A)
      (liftedRegularTotal.{u, v, z} k A) := by
  let U := ModuleCat.uliftFunctor.{z, max u v} k
  exact (HomotopyEquiv.ofIso (functorTotalIso U (NonUnital.cyclicBicomplex k A)).symm).trans
    ((U.mapHomotopyEquiv (comparisonHomotopyEquiv k A)).trans
      (HomotopyEquiv.ofIso (MixedComplex.mapConnesTotalIso U (regularMixed k A))))

/-- The actual homology comparison of the public alternating model. -/
def liftedComparisonHomologyIso (n : ℕ) :
    (CyclicCoefficients.cyclicModel.{z} k A).homology n ≅
      (liftedRegularTotal.{u, v, z} k A).homology n :=
  (liftedComparisonHomotopyEquiv.{u, v, z} k A).toHomologyIso n

/-- The actual algebra map of the lifted regular mixed models. -/
def liftedRegularAlgebraMap {B : Type v} [Ring B] [Algebra k B] (g : A →ₐ[k] B) :
    liftedRegularMixed.{u, v, z} k A ⟶ liftedRegularMixed.{u, v, z} k B :=
  (ModuleCat.uliftFunctor.{z, max u v} k).mapMixedComplex.map (regularAlgebraMap k g)

/-- The corresponding literal regular Connes total map. -/
def liftedRegularTotalMap {B : Type v} [Ring B] [Algebra k B] (g : A →ₐ[k] B) :
    liftedRegularTotal.{u, v, z} k A ⟶ liftedRegularTotal.{u, v, z} k B :=
  (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v z} k)).map
    (liftedRegularAlgebraMap.{u, v, z} k A g)

/-- The actual public alternating algebra map commutes with the constructed
lifted projection. The common lift is the one already used by that public map. -/
@[reassoc]
theorem liftedProjection_naturality {B : Type v} [Ring B] [Algebra k B]
    (g : A →ₐ[k] B) :
    CyclicCoefficients.algebraMap k g ≫
        (liftedComparisonHomotopyEquiv.{u, v, v} k B).hom =
      (liftedComparisonHomotopyEquiv.{u, v, v} k A).hom ≫
        liftedRegularTotalMap.{u, v, v} k A g := by
  let U := ModuleCat.uliftFunctor.{v, max u v} k
  let U₂ := (U.mapHomologicalComplex c).mapHomologicalComplex c
  let F := U.mapHomologicalComplex c
  have hmap : U₂.map (alternatingBicomplexMap k g) =
      NonUnital.cyclicBicomplexMap g.toNonUnitalAlgHom :=
    U₂.map_preimage _
  have htotal := functorTotalIso_hom_naturality U (NonUnital.cyclicBicomplex k A)
    (NonUnital.cyclicBicomplex k B) (alternatingBicomplexMap k g)
  have hinv :
      CyclicCoefficients.algebraMap k g ≫
          (functorTotalIso U (NonUnital.cyclicBicomplex k B)).inv =
        (functorTotalIso U (NonUnital.cyclicBicomplex k A)).inv ≫
          F.map (alternatingAlgebraMap k g) := by
    apply (cancel_mono (functorTotalIso U (NonUnital.cyclicBicomplex k B)).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, htotal, ← Category.assoc, Iso.inv_hom_id_assoc, hmap]
    rfl
  have hconnes := MixedComplex.mapConnesTotalIso_naturality U U (𝟙 U) (regularAlgebraMap k g)
  dsimp only [liftedComparisonHomotopyEquiv, HomotopyEquiv.trans, HomotopyEquiv.ofIso,
    Functor.mapHomotopyEquiv]
  rw [← Category.assoc, ← Category.assoc, hinv, Category.assoc,
    ← F.map_comp, projection_naturality, F.map_comp, Category.assoc]
  simpa only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
    Category.id_comp, NatTrans.mapMixedComplex_id, Category.id_comp,
    liftedRegularTotalMap, liftedRegularAlgebraMap, regularTotalMap] using
      congrArg (fun f => (functorTotalIso U (NonUnital.cyclicBicomplex k A)).inv ≫
        F.map (projection k A) ≫ f) hconnes

/-- The actual native resolved coefficient model of the original public cyclic total. -/
abbrev resolvedAlternating (M : ModuleCat.{max u w} k) :
    ChainComplex (ModuleCat.{max u v w z} k) ℕ :=
  ResolvedCoefficientTensor.model k (CyclicCoefficients.cyclicModel.{z} k A) M

/-- The actual resolved coefficient model of the lifted regular Connes total. -/
abbrev resolvedRegular (M : ModuleCat.{max u w} k) :
    ChainComplex (ModuleCat.{max u v w z} k) ℕ :=
  ResolvedCoefficientTensor.model k (liftedRegularTotal.{u, v, z} k A) M

/-- Arbitrary coefficient resolutions retain the computed cyclic-model homotopy equivalence. -/
def resolvedComparisonHomotopyEquiv (M : ModuleCat.{max u w} k) :
    HomotopyEquiv (resolvedAlternating.{u, v, w, z} k A M)
      (resolvedRegular.{u, v, w, z} k A M) :=
  ResolvedCoefficientTensor.complexHomotopyEquiv k
    (liftedComparisonHomotopyEquiv.{u, v, z} k A) M

/-- The resolved comparison is earned from the actual mapped homotopies,
including nonflat coefficient modules and nonflat algebras. -/
def resolvedComparisonIso (M : ModuleCat.{max u w} k) (n : ℕ) :
    (resolvedAlternating.{u, v, w, z} k A M).homology n ≅
      (resolvedRegular.{u, v, w, z} k A M).homology n :=
  (resolvedComparisonHomotopyEquiv.{u, v, w, z} k A M).toHomologyIso n

/-- Actual simultaneous coefficient and algebra maps preserve the resolved
comparison to the actual regular Connes model. -/
@[reassoc]
theorem resolvedComparison_naturality {B : Type v} [Ring B] [Algebra k B]
    (g : A →ₐ[k] B) {M N : ModuleCat.{max u w} k} (f : M ⟶ N) (n : ℕ) :
    CyclicCoefficients.baseChange k g f n ≫
        (resolvedComparisonIso.{u, v, w, v} k B N n).hom =
      (resolvedComparisonIso.{u, v, w, v} k A M n).hom ≫
        ResolvedCoefficientTensor.baseChange k
          (liftedRegularTotalMap.{u, v, v} k A g) f n :=
  ResolvedCoefficientTensor.complexHomologyIso_baseChange k
    (liftedComparisonHomotopyEquiv.{u, v, v} k A)
    (liftedComparisonHomotopyEquiv.{u, v, v} k B)
    (CyclicCoefficients.algebraMap k g) (liftedRegularTotalMap.{u, v, v} k A g)
    (liftedProjection_naturality k A g) f n

local instance (M : ModuleCat.{max u w} k) :
    PreservesFiniteColimits
      ((ModuleCat.tensorBifunctorAt.{u, max u w, max u v z} k).obj M) :=
  ModuleCat.projectiveCoefficientTensor_preservesFiniteColimits k M

/-- The actual coefficient mixed model, with its public coefficientwise B operator. -/
abbrev coefficientRegularMixed (M : ModuleCat.{max u w} k) :
    MixedComplex (ModuleCat.{max u v w z} k) :=
  ((MixedComplex.coefficientFunctor k).obj M).obj (liftedRegularMixed.{u, v, z} k A)

/-- Ordinary coefficient tensoring also preserves the actual homotopy equivalence.
The tensor-single and Connes-total comparisons are computed native isomorphisms. -/
def ordinaryComparisonHomotopyEquiv (M : ModuleCat.{max u w} k) :
    HomotopyEquiv
      (ResolvedCoefficientTensor.ordinaryModel k (CyclicCoefficients.cyclicModel.{z} k A) M)
        (coefficientRegularMixed.{u, v, w, z} k A M).connesTotal := by
  let F := (ModuleCat.tensorBifunctorAt.{u, max u w, max u v z} k).obj M
  exact (HomotopyEquiv.ofIso
      (ResolvedCoefficientTensor.ordinaryCoefficientTensorIso k
        (CyclicCoefficients.cyclicModel.{z} k A) M)).trans
    ((F.mapHomotopyEquiv (liftedComparisonHomotopyEquiv.{u, v, z} k A)).trans
      (HomotopyEquiv.ofIso
        (MixedComplex.mapConnesTotalIso F (liftedRegularMixed.{u, v, z} k A))))

/-- Actual ordinary coefficient cyclic homology is identified with the
canonical coefficient Connes homology, without a flatness premise. -/
def ordinaryComparisonIso (M : ModuleCat.{max u w} k) (n : ℕ) :
    (ResolvedCoefficientTensor.ordinaryModel k (CyclicCoefficients.cyclicModel.{z} k A) M).homology n ≅
      (coefficientRegularMixed.{u, v, w, z} k A M).connesTotal.homology n :=
  (ordinaryComparisonHomotopyEquiv.{u, v, w, z} k A M).toHomologyIso n

end ModuleCat.Algebra.Hochschild.CyclicConnes
