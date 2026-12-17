/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FGModuleDerivedHomology

/-!
# Actual homology detects quotient morphisms and quasi-isomorphisms

Native homology lifts to the localization of bounded finite-module complexes.
Its original-object charts show that equal quotient maps have equal native
homology maps and that a map is inverted precisely when its original ambient
map is a quasi-isomorphism. No category-level reflection of all isomorphisms
in the original bounded category is asserted.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **Equal original quotient maps have equal native homology maps.**

For bounded finite-module maps `f,g : K ⟶ L`, equality $Q_Rf=Q_Rg$
implies $H^j(f)=H^j(g)$ on the same original ambient module complexes.

Source: derived here. -/
theorem fgModuleDerivedQ_map_eq_implies_homology (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f g : K ⟶ L)
    (h : (fgModuleDerivedQ R).map f = (fgModuleDerivedQ R).map g) :
    HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j =
      HomologicalComplex.homologyMap ((fgModuleAmbient R).map g) j := by
  calc
    HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j =
        (fgDerivedHomologyFactors R j).inv.app K ≫
          (fgDerivedHomology R j).map ((fgModuleDerivedQ R).map f) ≫
          (fgDerivedHomologyFactors R j).hom.app L :=
      (fgDerivedHomology_map_Q_readout R j f).symm
    _ = (fgDerivedHomologyFactors R j).inv.app K ≫
          (fgDerivedHomology R j).map ((fgModuleDerivedQ R).map g) ≫
          (fgDerivedHomologyFactors R j).hom.app L := by rw [h]
    _ = HomologicalComplex.homologyMap ((fgModuleAmbient R).map g) j :=
      fgDerivedHomology_map_Q_readout R j g

/-- **Distinct original homology maps give distinct actual quotient maps.**

For a degree `j`, an observed inequality of the native maps $H^j(f)$ and
$H^j(g)$ proves $Q_Rf\ne Q_Rg$ without an assumed quotient outcome.

Source: derived here. -/
theorem fgModuleDerivedQ_map_ne_of_homology (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f g : K ⟶ L)
    (h : HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j ≠
      HomologicalComplex.homologyMap ((fgModuleAmbient R).map g) j) :
    (fgModuleDerivedQ R).map f ≠ (fgModuleDerivedQ R).map g := by
  intro heq
  exact h (fgModuleDerivedQ_map_eq_implies_homology R j f g heq)

/-- **An inverted original map has invertible actual homology in each degree.**

If $Q_Rf$ is an isomorphism, native functorial homology and the earned
original-object charts make $H^j(f)$ an isomorphism.

Source: derived here. -/
theorem fgModuleDerivedQ_map_isIso_homology (j : ℤ)
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L)
    [IsIso ((fgModuleDerivedQ R).map f)] :
    IsIso (HomologicalComplex.homologyMap ((fgModuleAmbient R).map f) j) := by
  rw [← fgDerivedHomology_map_Q_readout R j f]
  infer_instance

/-- **Actual quotient inversion reflects the original ambient quasi-isomorphism.**

For an original bounded finite-module map `f`, invertibility of $Q_Rf$
implies that the actual ambient module complex map is a quasi-isomorphism.
The conclusion is obtained degreewise from the constructed homology functors.

Source: derived here. -/
theorem fgModuleDerivedQ_reflects_quasiIso
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L)
    [IsIso ((fgModuleDerivedQ R).map f)] : QuasiIso ((fgModuleAmbient R).map f) := by
  constructor
  intro j
  exact (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ j).2
    (fgModuleDerivedQ_map_isIso_homology R j f)

/-- **The quotient inverts precisely the actual source quasi-isomorphisms.**

For bounded finite-module `f`, $Q_Rf$ is invertible if and only if its
original ambient module complex map is a quasi-isomorphism. No stronger
isomorphism-reflection statement about the original bounded category is used.

Source: derived here. -/
theorem fgModuleDerivedQ_map_isIso_iff
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    IsIso ((fgModuleDerivedQ R).map f) ↔ QuasiIso ((fgModuleAmbient R).map f) := by
  constructor
  · intro h
    letI : IsIso ((fgModuleDerivedQ R).map f) := h
    exact fgModuleDerivedQ_reflects_quasiIso R f
  · intro h
    exact Localization.inverts (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R) f h

/-- **The actual quasi-isomorphism class is exactly the quotient's inverted class.**

The class defined from original ambient homology equals the isomorphism
preimage under $Q_R$, pointwise on every original bounded finite-module map.

Source: derived here. -/
theorem fgModuleQuasiIsomorphisms_iff_quotientIsIso
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    fgModuleQuasiIsomorphisms R f ↔ IsIso ((fgModuleDerivedQ R).map f) :=
  (fgModuleDerivedQ_map_isIso_iff R f).symm

end CochainComplex.Bounded
