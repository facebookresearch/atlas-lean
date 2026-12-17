/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleHomology

/-!
# Original bounded coefficient maps read the actual derived homology maps

The native localization coefficient transformation is not a replacement for
the original tensor map. The earned quotient comparison and actual homology
charts recover that map on every original bounded finite-module complex.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory MulOpposite

universe u

namespace CochainComplex.Bounded

variable {R S : Type u} [Ring R] [Ring S]
    {E E' : Type u} [AddCommGroup E] [AddCommGroup E']
    [Module S E] [Module S E'] [Module Rᵐᵒᵖ E] [Module Rᵐᵒᵖ E']
    [SMulCommClass S Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E']
    [Module.Finite S E] [Module.Finite S E']
    [Module.Projective Rᵐᵒᵖ E] [Module.Projective Rᵐᵒᵖ E']

/-- **The derived coefficient map recovers the original quotient tensor map.**

For an actual right-linear `f : E →ₗ[S] E'` and bounded `K`, conjugating
$D(f)_{Q_RK}$ by the earned comparisons gives exactly $Q_S(T(f)_K)$.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_readout (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) :
    (projectiveBimoduleDerivedFactors E).inv.app K ≫
        (projectiveBimoduleCoefficient f hf).app ((fgModuleDerivedQ R).obj K) ≫
        (projectiveBimoduleDerivedFactors E').hom.app K =
      (fgModuleDerivedQ S).map ((bimoduleTensorTransformation f hf).app K) := by
  change (Localization.Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
      (projectiveBimoduleDerived (S := S) E)).inv.app K ≫ _ ≫
      (Localization.Lifting.iso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
        (bimoduleTensor (R := R) (S := S) E' ⋙ fgModuleDerivedQ S)
        (projectiveBimoduleDerived (S := S) E')).hom.app K = _
  rw [projectiveBimoduleCoefficient_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- **The actual derived tensor homology chart uses only earned native Isos.**

For `K` and degree `j`, identify $H^j(D_EQ_RK)$ with the native homology
of the original ambient tensor complex $T_EK$ through its actual quotient
and homology factorizations.

Source: derived here. -/
def projectiveBimoduleCoefficientHomologyChart
    (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
    [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    (fgDerivedHomology S j).obj
        ((projectiveBimoduleDerived (S := S) E).obj ((fgModuleDerivedQ R).obj K)) ≅
      ((fgModuleAmbient S).obj ((bimoduleTensor (S := S) E).obj K)).homology j :=
  (fgDerivedHomology S j).mapIso ((projectiveBimoduleDerivedFactors E).app K) ≪≫
    fgDerivedHomologyObjIso S ((bimoduleTensor (S := S) E).obj K) j

/-- **Reading the actual derived coefficient homology gives original tensor homology.**

For `f`, `K` and `j`, the native homology image of $D(f)$, conjugated by
the actual charts, is $H^j(T(f)_K)$ on the original ambient module complexes.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_homology_readout (f : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) (j : ℤ) :
    (projectiveBimoduleCoefficientHomologyChart E K j).inv ≫
        (fgDerivedHomology S j).map
          ((projectiveBimoduleCoefficient f hf).app ((fgModuleDerivedQ R).obj K)) ≫
        (projectiveBimoduleCoefficientHomologyChart E' K j).hom =
      HomologicalComplex.homologyMap
        ((fgModuleAmbient S).map ((bimoduleTensorTransformation f hf).app K)) j := by
  have hm := congrArg ((fgDerivedHomology S j).map)
    (projectiveBimoduleCoefficient_readout f hf K)
  simp only [Functor.map_comp, Category.assoc] at hm
  have hw := congrArg (fun a =>
      (fgDerivedHomologyFactors S j).inv.app ((bimoduleTensor (S := S) E).obj K) ≫ a ≫
        (fgDerivedHomologyFactors S j).hom.app ((bimoduleTensor (S := S) E').obj K)) hm
  calc
    _ = (fgDerivedHomologyFactors S j).inv.app ((bimoduleTensor (S := S) E).obj K) ≫
          (fgDerivedHomology S j).map
            ((fgModuleDerivedQ S).map ((bimoduleTensorTransformation f hf).app K)) ≫
          (fgDerivedHomologyFactors S j).hom.app ((bimoduleTensor (S := S) E').obj K) := by
      simpa only [projectiveBimoduleCoefficientHomologyChart, Iso.trans_inv,
        Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
        fgDerivedHomologyObjIso, Category.assoc] using hw
    _ = _ := fgDerivedHomology_map_Q_readout S j ((bimoduleTensorTransformation f hf).app K)

/-- **An actual coefficient homology distinction survives native localization.**

If two right-linear coefficient maps have different original tensor
degree-`j` homology maps on `K`, their actual derived coefficient components
at $Q_RK$ are different. The chart proof supplies the implication.

Source: derived here. -/
theorem projectiveBimoduleCoefficient_ne_of_homology
    (f g : E →ₗ[S] E')
    (hf : ∀ (r : R) (e : E), f (op r • e) = op r • f e)
    (hg : ∀ (r : R) (e : E), g (op r • e) = op r • g e)
    (K : CochainComplex.Bounded (FGModuleCat.{u} R)) (j : ℤ)
    (h : HomologicalComplex.homologyMap
        ((fgModuleAmbient S).map ((bimoduleTensorTransformation f hf).app K)) j ≠
      HomologicalComplex.homologyMap
        ((fgModuleAmbient S).map ((bimoduleTensorTransformation g hg).app K)) j) :
    (projectiveBimoduleCoefficient f hf).app ((fgModuleDerivedQ R).obj K) ≠
      (projectiveBimoduleCoefficient g hg).app ((fgModuleDerivedQ R).obj K) := by
  intro heq
  apply h
  rw [← projectiveBimoduleCoefficient_homology_readout f hf K j,
    ← projectiveBimoduleCoefficient_homology_readout g hg K j, heq]

end CochainComplex.Bounded
