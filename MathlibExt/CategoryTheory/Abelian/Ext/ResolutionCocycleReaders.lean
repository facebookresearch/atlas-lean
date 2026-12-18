/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionSingleCocycle
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionCohomologyNaturality

/-!
# All-degree naturality of the native projective Ext reader

The existing inverse projective cohomology equivalence is natural under
actual compatible projective-resolution maps and coefficient arrows.
The original single-cocycle ExtMk reader has the same laws in every degree.
Actual identity lifts transport the same Ext class between specified
models; independent category and Ext universes are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution X') (n : ℕ)

/-- The actual native inverse Ext equivalence is natural in the coefficient object. -/
theorem extEquivCohomologyClass_symm_postcomp (g : Y ⟶ Y')
    (x : CohomologyClass P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass.symm
        (CohomologyClass.postcompMap ((singleFunctor C 0).map g) x) =
      (P.extEquivCohomologyClass.symm x).comp (Ext.mk₀ g) (add_zero n) := by
  apply P.extEquivCohomologyClass.injective
  have h := extEquivCohomologyClass_postcomp (P := P) (n := n) g
    (P.extEquivCohomologyClass.symm x)
  simpa only [Equiv.apply_symm_apply] using h

/-- The actual native inverse Ext equivalence is natural under every compatible resolution lift. -/
theorem extEquivCohomologyClass_symm_precomp {f : X ⟶ X'} (φ : Hom P Q f)
    (x : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass.symm (CohomologyClass.precompMap φ.hom' x) =
      (Ext.mk₀ f).comp (Q.extEquivCohomologyClass.symm x) (zero_add n) := by
  apply P.extEquivCohomologyClass.injective
  have h := extEquivCohomologyClass_precomp (P := P) (Q := Q) (n := n) φ
    (Q.extEquivCohomologyClass.symm x)
  simpa only [Equiv.apply_symm_apply] using h

/-- Every actual identity lift keeps the same original Ext class between specified resolutions. -/
theorem extEquivCohomologyClass_symm_identity (Q : ProjectiveResolution X)
    (φ : Hom P Q (𝟙 X))
    (x : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass.symm (CohomologyClass.precompMap φ.hom' x) =
      Q.extEquivCohomologyClass.symm x := by
  simpa only [Ext.mk₀_id_comp] using extEquivCohomologyClass_symm_precomp P Q n φ x

/-- Actual compatible lifts of the same source arrow have equal native inverse Ext readers. -/
theorem extEquivCohomologyClass_symm_same_lift {f : X ⟶ X'} (φ ψ : Hom P Q f)
    (x : CohomologyClass Q.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass.symm (CohomologyClass.precompMap φ.hom' x) =
      P.extEquivCohomologyClass.symm (CohomologyClass.precompMap ψ.hom' x) := by
  rw [extEquivCohomologyClass_symm_precomp, extEquivCohomologyClass_symm_precomp]

/-- Actual coefficient maps preserve ExtMk of the original arrow of an arbitrary single cocycle. -/
theorem extMk_singleCocycle_postcomp (g : Y ⟶ Y')
    (z : Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extMk (singleCocycleArrow P n (z.postcomp ((singleFunctor C 0).map g))) (n + 1) rfl
        (singleCocycleArrow_closed P n _) =
      (P.extMk (singleCocycleArrow P n z) (n + 1) rfl (singleCocycleArrow_closed P n z)).comp
        (Ext.mk₀ g) (add_zero n) := by
  simpa only [extMk_singleCocycle_eq, CohomologyClass.postcompMap_mk] using
    extEquivCohomologyClass_symm_postcomp P n g (CohomologyClass.mk z)

/-- Actual source lifts preserve ExtMk of the original degree component of a single cocycle. -/
theorem extMk_singleCocycle_precomp {f : X ⟶ X'} (φ : Hom P Q f)
    (z : Cocycle Q.cochainComplex ((singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extMk (singleCocycleArrow P n (z.precomp φ.hom')) (n + 1) rfl
        (singleCocycleArrow_closed P n _) =
      (Ext.mk₀ f).comp
        (Q.extMk (singleCocycleArrow Q n z) (n + 1) rfl (singleCocycleArrow_closed Q n z))
        (zero_add n) := by
  simpa only [extMk_singleCocycle_eq, CohomologyClass.precompMap_mk] using
    extEquivCohomologyClass_symm_precomp P Q n φ (CohomologyClass.mk z)

end CategoryTheory.ProjectiveResolution
