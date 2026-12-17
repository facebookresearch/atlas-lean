/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedBimoduleTensor
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Native homology of the actual bounded finite-module localization

The source quasi-isomorphisms are defined by the original module complexes.
Their native homology functors therefore invert them, and localization gives
actual homology functors without a vanishing or comparison-Iso assumption.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **The original bounded module homology functor.**

For degree `j`, send a bounded finite-module complex `K` to the native
$H^j$ of its original ambient `ModuleCat R` complex.

Source: derived here. -/
abbrev fgBoundedHomology (j : ℤ) :
    CochainComplex.Bounded (FGModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  fgModuleAmbient R ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) j

/-- **Original homology inverts the actual source quasi-isomorphisms.**

For a map `f` in the stated ambient quasi-isomorphism class, its native
degree-`j` homology map is an isomorphism. This is the source definition,
not a supplied outcome premise for a tensor functor.

Source: derived here. -/
theorem fgBoundedHomology_inverts (j : ℤ) :
    (fgModuleQuasiIsomorphisms R).IsInvertedBy (fgBoundedHomology R j) := by
  intro K L f hf
  haveI : QuasiIso ((fgModuleAmbient R).map f) := hf
  change IsIso (HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j)
  exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ j).1 inferInstance

/-- **Homology of the actual localized finite-module category.**

The functor $H^j:D^b_{\mathrm{FG}}(R)\to\mathrm{Mod}_R$ is the native
localization lift of the original ambient degree-`j` homology.

Source: derived here. -/
abbrev fgDerivedHomology (j : ℤ) : FGModuleDerived R ⥤ ModuleCat.{u} R :=
  Localization.lift (fgBoundedHomology R j) (fgBoundedHomology_inverts R j)
    (fgModuleDerivedQ R)

/-- **The localized homology functor has its native source factorization.**

The original quotient functor and actual degree-`j` homology satisfy
$Q_R;H^j\cong H^j_{\mathrm{bounded}}$ through the earned lifting Iso.

Source: derived here. -/
def fgDerivedHomologyFactors (j : ℤ) :
    fgModuleDerivedQ R ⋙ fgDerivedHomology R j ≅ fgBoundedHomology R j :=
  Localization.fac (fgBoundedHomology R j) (fgBoundedHomology_inverts R j)
    (fgModuleDerivedQ R)

/-- **The actual quotient-object homology is the original module homology.**

For bounded `K`, the native chart identifies $H^j(Q_RK)$ with the homology
of its original ambient complex, preserving both directions.

Source: derived here. -/
def fgDerivedHomologyObjIso (K : CochainComplex.Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    (fgDerivedHomology R j).obj ((fgModuleDerivedQ R).obj K) ≅
      ((fgModuleAmbient R).obj K).homology j :=
  (fgDerivedHomologyFactors R j).app K

/-- **The original complex map commutes with the quotient homology charts.**

For `f : K ⟶ L`, the two maps from $H^j(Q_RK)$ to the original ambient
$H^j(L)$ agree under the native factorization components.

Source: derived here. -/
theorem fgDerivedHomologyFactors_naturality (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    (fgDerivedHomology R j).map ((fgModuleDerivedQ R).map f) ≫
        (fgDerivedHomologyFactors R j).hom.app L =
      (fgDerivedHomologyFactors R j).hom.app K ≫
        HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j :=
  (fgDerivedHomologyFactors R j).hom.naturality f

/-- **Conjugating the actual localized homology map gives the original map.**

The map $H^j(Q_Rf)$, read through the native object charts, is exactly
$H^j(f)$ of the original ambient module complex.

Source: derived here. -/
theorem fgDerivedHomology_map_Q_readout (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    (fgDerivedHomologyFactors R j).inv.app K ≫
        (fgDerivedHomology R j).map ((fgModuleDerivedQ R).map f) ≫
        (fgDerivedHomologyFactors R j).hom.app L =
      HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j := by
  rw [Category.assoc, fgDerivedHomologyFactors_naturality,
    ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end CochainComplex.Bounded
