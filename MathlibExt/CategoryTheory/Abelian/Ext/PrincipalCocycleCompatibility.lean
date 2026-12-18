/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionModelNaturality
public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalExtCocycles

/-!
# The all-degree native reader and the original principal degree-one sign

The general single-cocycle arrow reader specializes to the original
negative canonical coefficient in the principal presentation. Its native
ExtMk element is the same positive Yoneda class proved by the actual cone
comparison. Both original right and left principal modules and every
supplied projective model keep their explicit positive cocycle classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian
open CochainComplex.HomComplex

namespace CategoryTheory.ProjectiveResolution

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (S : ShortComplex C) (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂]
  {Y : C} (k : S.X₁ ⟶ Y)

/-- The general native degree-one arrow reader recovers the actual signed canonical coefficient. -/
theorem ofPresentation_singleCocycleArrow :
    singleCocycleArrow (ofPresentation S hS) 1 (presentationCoefficientCocycle S hS (-k)) = -k := by
  rw [presentationCoefficientCocycle, singleCocycleArrow_toSingleMk]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- General ExtMk of the original negative canonical single cocycle is the positive Yoneda class. -/
theorem ofPresentation_singleCocycleExtMk_positive :
    (ofPresentation S hS).extMk
        (singleCocycleArrow (ofPresentation S hS) 1 (presentationCoefficientCocycle S hS (-k)))
        2 rfl (singleCocycleArrow_closed _ _ _) =
      hS.extClass.comp (Ext.mk₀ k) (add_zero 1) := by
  rw [extMk_singleCocycle_eq, ← ofPresentation_extEquiv_extClass_comp S hS k]
  exact (ofPresentation S hS).extEquivCohomologyClass.symm_apply_apply _

end CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R]

/-- The all-degree ExtMk reader retains the original positive right-principal class. -/
theorem rightPrincipalExtPositiveCocycle_extMk (M : ModuleCat.{max u v} Rᵐᵒᵖ)
    (a : R) (ha : IsLeftRegular a) (P : ProjectiveResolution (quotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P (projectiveResolution.{u, v} R a ha) (𝟙 _)) (m : M) :
    P.extMk (ProjectiveResolution.singleCocycleArrow P 1
        (rightPrincipalExtPositiveCocycle R M a ha P φ m)) 2 rfl
        (ProjectiveResolution.singleCocycleArrow_closed _ _ _) =
      quotientExtOneClass R M a ha m := by
  rw [ProjectiveResolution.extMk_singleCocycle_eq]
  exact rightPrincipalExtPositiveCocycle_ext R M a ha P φ m

/-- The all-degree ExtMk reader retains the original positive left-principal class. -/
theorem leftPrincipalExtPositiveCocycle_extMk (N : ModuleCat.{max u v} R)
    (a : R) (ha : IsRightRegular a) (P : ProjectiveResolution (leftQuotient.{u, v} R a))
    (φ : ProjectiveResolution.Hom P
      (ProjectiveResolution.ofPresentation (leftSequence R a) (leftSequence_shortExact R a ha))
      (𝟙 _)) (n : N) :
    P.extMk (ProjectiveResolution.singleCocycleArrow P 1
        (leftPrincipalExtPositiveCocycle R N a ha P φ n)) 2 rfl
        (ProjectiveResolution.singleCocycleArrow_closed _ _ _) =
      leftQuotientExtOneClass R N a ha n := by
  rw [ProjectiveResolution.extMk_singleCocycle_eq]
  exact leftPrincipalExtPositiveCocycle_ext R N a ha P φ n

end ModuleCat.RegularElement
