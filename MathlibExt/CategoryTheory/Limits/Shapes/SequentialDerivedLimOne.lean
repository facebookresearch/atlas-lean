/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeAcyclic
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeResolution
public import MathlibExt.CategoryTheory.Abelian.RightDerived.LongExact

/-!
# The first right-derived inverse limit is the sequential difference cokernel

Let C be abelian with enough injectives and exact countable products. The canonical cofree
resolution of an inverse sequence has two limit-acyclic terms. Its native derived connecting
map therefore identifies the first right-derived limit with a cokernel, and all higher
right-derived limits vanish. The cofree product charts identify that actual cokernel map with
the identity-minus-shift difference on the original sequence product. The resulting comparison
retains the original degree-zero unit and the original lim-one quotient projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped ZeroObject

universe u v

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The native cofree limit comparison, reindexed to the original natural-number product. -/
def sequentialCofreeLimitProductIso (X : ℕᵒᵖ ⥤ C) :
    limit ((sequentialCofreeFunctor C).obj X) ≅ sequentialProduct X :=
  discreteCofreeLimitIso C ((sequentialRestriction C).obj X) ≪≫
    (Pi.reindex (⟨op, unop, fun _ => rfl, fun _ => rfl⟩ : ℕ ≃ ℕᵒᵖ)
      (fun i : ℕᵒᵖ => X.obj i)).symm

/-- The n-th original product coordinate is the cofree limit projection followed by its counit.
-/
@[reassoc]
theorem sequentialCofreeLimitProductIso_hom_π (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialCofreeLimitProductIso C X).hom ≫ Pi.π _ n =
      limit.π ((sequentialCofreeFunctor C).obj X) (op n) ≫
        (sequentialDiscreteInclusion.ranCounit.app
          ((sequentialRestriction C).obj X)).app (Discrete.mk (op n)) := by
  dsimp only [sequentialCofreeLimitProductIso]
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Pi.reindex_inv_π,
    discreteCofreeLimitIso_hom_π]

/-- Every finite-prefix coordinate of the limit is the same original product coordinate. -/
@[reassoc]
theorem sequentialCofreeLimitProductIso_finite_π (X : ℕᵒᵖ ⥤ C) (m : ℕ)
    (i : Fin (m + 1)) :
    limit.π ((sequentialCofreeFunctor C).obj X) (op m) ≫
        (sequentialCofreePrefixIso C X m).hom ≫ Pi.π _ i =
      (sequentialCofreeLimitProductIso C X).hom ≫ Pi.π _ i.val := by
  rw [sequentialCofreePrefixIso_hom_π, limit.w_assoc,
    sequentialCofreeLimitProductIso_hom_π]

/-- The cofree product chart carries the original limit unit to the native limit-to-product map.
-/
@[reassoc]
theorem sequentialCofreeLimitProductIso_unit (X : ℕᵒᵖ ⥤ C) :
    (lim (J := ℕᵒᵖ) (C := C)).map ((sequentialCofreeUnit C).app X) ≫
        (sequentialCofreeLimitProductIso C X).hom = sequentialLimitToProduct X := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialCofreeLimitProductIso_hom_π, limMap_π_assoc,
    sequentialLimitToProduct_π]
  have ht := sequentialDiscreteInclusion.ranCounit_app_app_ranAdjunction_unit_app_app
    X (Discrete.mk (op n))
  change limit.π X (op n) ≫
      (((sequentialCofreeUnit C).app X).app (op n) ≫
        (sequentialDiscreteInclusion.ranCounit.app
          ((sequentialRestriction C).obj X)).app (Discrete.mk (op n))) = _
  rw [ht, Category.comp_id]

/-- Removing the zero initial coefficient from the shifted product gives the original product.
The inverse inserts zero and retains every original coefficient. -/
def sequentialCofreeShiftProductIso (X : ℕᵒᵖ ⥤ C) :
    sequentialProduct (sequentialCofreeShift C X) ≅ sequentialProduct X where
  hom := Pi.lift fun n => Pi.π _ (n + 1)
  inv := Pi.lift fun n => match n with
    | 0 => 0
    | n + 1 => Pi.π _ n
  hom_inv_id := by
    apply Pi.hom_ext
    intro n
    cases n with
    | zero => exact (isZero_zero C).eq_of_tgt _ _
    | succ n => simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, Pi.lift_comp_π, Category.id_comp]

/-- The n-th original coefficient is the shifted product coordinate n+1. -/
@[reassoc]
theorem sequentialCofreeShiftProductIso_hom_π (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialCofreeShiftProductIso C X).hom ≫ Pi.π _ n = Pi.π _ (n + 1) :=
  Pi.lift_comp_π _ _

/-- The shifted cofree limit has the same original product after its zero coefficient is removed.
-/
def sequentialCofreeSecondLimitProductIso (X : ℕᵒᵖ ⥤ C) :
    limit ((sequentialCofreeSecondFunctor C).obj X) ≅ sequentialProduct X :=
  sequentialCofreeLimitProductIso C (sequentialCofreeShift C X) ≪≫
    sequentialCofreeShiftProductIso C X

/-- In the original product charts, the actual cofree resolution differential is exactly the
native identity-minus-shift difference, with no sign or degree change. -/
@[reassoc]
theorem sequentialCofreeDifference_limit_chart (X : ℕᵒᵖ ⥤ C) :
    (lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X) ≫
        (sequentialCofreeSecondLimitProductIso C X).hom =
      (sequentialCofreeLimitProductIso C X).hom ≫ sequentialDifference X := by
  apply Pi.hom_ext
  intro n
  have hlast :
      (sequentialCofreePrefixIso C (sequentialCofreeShift C X) (n + 1)).hom ≫
          Pi.π _ (Fin.last n).succ =
        (sequentialDiscreteInclusion.ranCounit.app
          ((sequentialRestriction C).obj (sequentialCofreeShift C X))).app
            (Discrete.mk (op (n + 1))) := by
    rw [sequentialCofreePrefixIso_hom_π]
    have h : (homOfLE (Nat.le_of_lt_succ (Fin.last n).succ.isLt)).op =
        𝟙 (op (n + 1)) := Subsingleton.elim _ _
    rw [h, Functor.map_id, Category.id_comp]
  rw [Category.assoc]
  change (lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X) ≫
      ((sequentialCofreeLimitProductIso C (sequentialCofreeShift C X)).hom ≫
        (sequentialCofreeShiftProductIso C X).hom) ≫ Pi.π _ n = _
  rw [Category.assoc, sequentialCofreeShiftProductIso_hom_π,
    sequentialCofreeLimitProductIso_hom_π, limMap_π_assoc, ← hlast,
    sequentialCofreeDifferenceStage_π_succ]
  simp only [Preadditive.comp_sub, Category.assoc, sequentialDifference_π,
    sequentialCofreeLimitProductIso_finite_π,
    sequentialCofreeLimitProductIso_finite_π_assoc]

section Derived

variable [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]

/-- Both cofree resolution terms are acyclic, so every right-derived limit in degree n+2 is zero.
-/
theorem sequential_isZero_rightDerived_add_two (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (n + 2)).obj X) := by
  let S := sequentialCofreeResolution C X
  obtain ⟨w, h⟩ := RDexact_A (lim (J := ℕᵒᵖ) (C := C)) (n + 1) S
    (sequentialCofreeResolution_shortExact C X)
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  exact h.isZero_of_both_isZero
    (sequentialCofree_isZero_rightDerived_succ C
      ((sequentialRestriction C).obj (sequentialCofreeShift C X)) n)
    (sequentialCofree_isZero_rightDerived_succ C ((sequentialRestriction C).obj X) (n + 1))

/-- The degree-zero native unit followed by the derived connecting map of the actual cofree
resolution gives its original limit-to-first-derived-limit boundary. -/
def sequentialCofreeDerivedConnecting (X : ℕᵒᵖ ⥤ C) :
    limit ((sequentialCofreeSecondFunctor C).obj X) ⟶
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj X :=
  let S := sequentialCofreeResolution C X
  (lim (J := ℕᵒᵖ) (C := C)).toRightDerivedZero.app S.X₃ ≫
    RDdelta (lim (J := ℕᵒᵖ) (C := C)) 0 S (sequentialCofreeResolution_shortExact C X)
      (injectiveResolution S.X₁) (injectiveResolution S.X₃)

/-- The original cofree difference followed by the unit-normalized native boundary is zero. -/
@[reassoc]
theorem sequentialCofreeDifference_comp_derivedConnecting (X : ℕᵒᵖ ⥤ C) :
    (lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X) ≫
      sequentialCofreeDerivedConnecting C X = 0 := by
  let S := sequentialCofreeResolution C X
  let F := lim (J := ℕᵒᵖ) (C := C)
  obtain ⟨w, _⟩ := RDexact_C F 0 S (sequentialCofreeResolution_shortExact C X)
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  change F.map S.g ≫ F.toRightDerivedZero.app S.X₃ ≫
      RDdelta F 0 S (sequentialCofreeResolution_shortExact C X)
        (injectiveResolution S.X₁) (injectiveResolution S.X₃) = 0
  rw [← Category.assoc, F.toRightDerivedZero.naturality S.g, Category.assoc, w, comp_zero]

/-- The unit-normalized boundary is epic because the first cofree resolution term has zero first
right-derived limit. -/
instance sequentialCofreeDerivedConnecting_epi (X : ℕᵒᵖ ⥤ C) :
    Epi (sequentialCofreeDerivedConnecting C X) := by
  let S := sequentialCofreeResolution C X
  let F := lim (J := ℕᵒᵖ) (C := C)
  obtain ⟨w, h⟩ := RDexact_A F 0 S (sequentialCofreeResolution_shortExact C X)
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  have hz := sequentialCofree_isZero_rightDerived_succ C ((sequentialRestriction C).obj X) 0
  haveI : Epi (RDdelta F 0 S (sequentialCofreeResolution_shortExact C X)
      (injectiveResolution S.X₁) (injectiveResolution S.X₃)) :=
    (ShortComplex.exact_iff_epi _ (hz.eq_zero_of_tgt _)).1 h
  change Epi (F.toRightDerivedZero.app S.X₃ ≫
    RDdelta F 0 S (sequentialCofreeResolution_shortExact C X)
      (injectiveResolution S.X₁) (injectiveResolution S.X₃))
  infer_instance

/-- The original cofree limit difference and its unit-normalized connecting map form a complex.
-/
def sequentialCofreeDerivedCokernelSequence (X : ℕᵒᵖ ⥤ C) : ShortComplex C :=
  ShortComplex.mk ((lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X))
    (sequentialCofreeDerivedConnecting C X)
    (sequentialCofreeDifference_comp_derivedConnecting C X)

/-- The degree-zero unit is an isomorphism for the left-exact limit functor, and transports the
native derived long exact sequence to exactness of the original cofree limit sequence. -/
theorem sequentialCofreeDerivedCokernelSequence_exact (X : ℕᵒᵖ ⥤ C) :
    (sequentialCofreeDerivedCokernelSequence C X).Exact := by
  let S := sequentialCofreeResolution C X
  let F := lim (J := ℕᵒᵖ) (C := C)
  obtain ⟨w, h⟩ := RDexact_C F 0 S (sequentialCofreeResolution_shortExact C X)
    (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  let T := ShortComplex.mk ((F.rightDerived 0).map S.g)
    (RDdelta F 0 S (sequentialCofreeResolution_shortExact C X)
      (injectiveResolution S.X₁) (injectiveResolution S.X₃)) w
  let e : sequentialCofreeDerivedCokernelSequence C X ≅ T :=
    ShortComplex.isoMk (asIso (F.toRightDerivedZero.app S.X₂))
      (asIso (F.toRightDerivedZero.app S.X₃)) (Iso.refl _)
      (F.toRightDerivedZero.naturality S.g).symm
      (by simp only [sequentialCofreeDerivedConnecting, Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm h

/-- The actual first right-derived limit is the cokernel of the actual cofree limit difference.
This uses its earned native connecting map and exactness, not an assumed comparison. -/
def sequentialCofreeDerivedCokernelIso (X : ℕᵒᵖ ⥤ C) :
    cokernel ((lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X)) ≅
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj X := by
  haveI : Epi (sequentialCofreeDerivedCokernelSequence C X).g := by
    change Epi (sequentialCofreeDerivedConnecting C X)
    infer_instance
  exact (cokernelIsCokernel _).coconePointUniqueUpToIso
    (sequentialCofreeDerivedCokernelSequence_exact C X).gIsCokernel

/-- The cokernel comparison carries the original quotient projection to the unit-normalized
native derived connecting map. -/
@[reassoc]
theorem sequentialCofreeDerivedCokernelIso_π_hom (X : ℕᵒᵖ ⥤ C) :
    cokernel.π ((lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X)) ≫
        (sequentialCofreeDerivedCokernelIso C X).hom =
      sequentialCofreeDerivedConnecting C X :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The native first right-derived inverse limit is the concrete identity-minus-shift cokernel of
the original inverse sequence, under enough injectives and exact countable products. -/
def sequentialRightDerivedOneIsoLimOne (X : ℕᵒᵖ ⥤ C) :
    ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj X ≅ sequentialLimOne X :=
  (sequentialCofreeDerivedCokernelIso C X).symm ≪≫
    cokernel.mapIso _ (sequentialDifference X) (sequentialCofreeLimitProductIso C X)
      (sequentialCofreeSecondLimitProductIso C X) (sequentialCofreeDifference_limit_chart C X)

/-- The comparison retains the original product quotient: the unit-normalized connecting map,
followed by the comparison, is the second cofree product chart followed by native lim-one π. -/
@[reassoc]
theorem sequentialRightDerivedOneIsoLimOne_connecting (X : ℕᵒᵖ ⥤ C) :
    sequentialCofreeDerivedConnecting C X ≫ (sequentialRightDerivedOneIsoLimOne C X).hom =
      (sequentialCofreeSecondLimitProductIso C X).hom ≫ sequentialLimOneπ X := by
  rw [← sequentialCofreeDerivedCokernelIso_π_hom]
  simp only [sequentialRightDerivedOneIsoLimOne, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  change cokernel.π _ ≫ cokernel.desc _
      ((sequentialCofreeSecondLimitProductIso C X).hom ≫ sequentialLimOneπ X) _ = _
  exact cokernel.π_desc _ _ _

end Derived

end CategoryTheory.Limits
