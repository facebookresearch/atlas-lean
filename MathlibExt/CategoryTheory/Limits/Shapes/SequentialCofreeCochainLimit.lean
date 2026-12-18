/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeCochain
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOne

/-!
# The cofree cochain limit is the original Roos complex

The limit of the cofree two-term cochain tower is computed by applying inverse limit to the
complex of sequence-valued objects. Its native limit cone is verified in every cochain degree.
The actual cofree product charts identify this complex with the original sequence product in
degrees zero and one and its identity-minus-shift difference. Native kernel and cokernel charts
therefore give original limit and lim-one as its homology, without homology-limit preservation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped ZeroObject

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- Applying the original inverse-limit functor to the actual sequence-valued two-term complex.
-/
abbrev limitComplex (X : ℕᵒᵖ ⥤ C) : CochainComplex C ℕ :=
  ((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (complex C X)

/-- The limit differential from zero to one is the map of the actual cofree difference. -/
@[simp]
theorem limitComplex_d_zero_one (X : ℕᵒᵖ ⥤ C) :
    (limitComplex C X).d 0 1 =
      (lim (J := ℕᵒᵖ) (C := C)).map (sequentialCofreeDifference C X) :=
  congrArg (fun f => (lim (J := ℕᵒᵖ) (C := C)).map f)
    (CochainComplex.of_d (objects C X) (differential C X) 0)

/-- All consecutive limit differentials leaving a positive degree are zero. -/
@[simp]
theorem limitComplex_d_succ (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    (limitComplex C X).d (k + 1) (k + 1 + 1) = 0 := by
  simpa only [differential, Functor.map_zero] using
    congrArg (fun f => (lim (J := ℕᵒᵖ) (C := C)).map f)
      (CochainComplex.of_d (objects C X) (differential C X) (k + 1))

/-- The limit of a zero sequence is zero, so all limit-complex objects after degree one are zero.
-/
theorem isZero_limitComplex_obj_add_two (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    IsZero ((limitComplex C X).X (k + 2)) :=
  (lim (J := ℕᵒᵖ) (C := C)).map_isZero (isZero_zero (ℕᵒᵖ ⥤ C))

/-- The original limit projections in each degree are chain maps to each cofree stage. -/
def limitCone (X : ℕᵒᵖ ⥤ C) : Cone (tower C X) where
  pt := limitComplex C X
  π :=
    { app := fun t => CochainComplex.ofHom (fun k => limit.π (objects C X k) t)
        (fun k => (limMap_π ((complex C X).d k (k + 1)) t).symm)
      naturality := fun t t' f => by
        apply HomologicalComplex.hom_ext
        intro k
        change 𝟙 _ ≫ limit.π (objects C X k) t' =
          limit.π (objects C X k) t ≫ (objects C X k).map f
        rw [Category.id_comp]
        exact (limit.w (objects C X k) f).symm }

/-- Native degreewise evaluation verifies that the actual cofree limit cone is limiting. -/
def limitConeIsLimit (X : ℕᵒᵖ ⥤ C) : IsLimit (limitCone C X) := by
  apply HomologicalComplex.isLimitOfEval (tower C X)
  intro k
  change IsLimit (limit.cone (objects C X k))
  exact limit.isLimit (objects C X k)

/-- The two original sequence products, with zero objects in every later degree. -/
abbrev roosObjects (X : ℕᵒᵖ ⥤ C) : ℕ → C
  | 0 => sequentialProduct X
  | 1 => sequentialProduct X
  | k + 2 => 0

/-- The native identity-minus-shift difference is the only nonzero Roos differential. -/
def roosDifferential (X : ℕᵒᵖ ⥤ C) : ∀ k : ℕ, roosObjects C X k ⟶ roosObjects C X (k + 1)
  | 0 => sequentialDifference X
  | k + 1 => 0

/-- The original two-term Roos complex, built before any homology reader. -/
abbrev roosComplex (X : ℕᵒᵖ ⥤ C) : CochainComplex C ℕ :=
  CochainComplex.of (roosObjects C X) (roosDifferential C X) (fun k => by
    cases k <;> simp only [roosDifferential, comp_zero, zero_comp])

/-- The original sequence difference is the zero-to-one Roos differential. -/
@[simp]
theorem roosComplex_d_zero_one (X : ℕᵒᵖ ⥤ C) :
    (roosComplex C X).d 0 1 = sequentialDifference X :=
  CochainComplex.of_d (roosObjects C X) (roosDifferential C X) 0

/-- All consecutive Roos differentials leaving a positive degree are zero. -/
@[simp]
theorem roosComplex_d_succ (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    (roosComplex C X).d (k + 1) (k + 1 + 1) = 0 :=
  CochainComplex.of_d (roosObjects C X) (roosDifferential C X) (k + 1)

/-- The original cofree product charts give a chain map to the original Roos complex. -/
def limitComplexToRoos (X : ℕᵒᵖ ⥤ C) : limitComplex C X ⟶ roosComplex C X :=
  CochainComplex.ofHom (fun k => match k with
    | 0 => (sequentialCofreeLimitProductIso C X).hom
    | 1 => (sequentialCofreeSecondLimitProductIso C X).hom
    | k + 2 => 0) (fun k => by
      cases k with
      | zero =>
        simpa only [limitComplex_d_zero_one, roosComplex_d_zero_one] using
          (sequentialCofreeDifference_limit_chart C X).symm
      | succ k => simp only [limitComplex_d_succ, roosComplex_d_succ, comp_zero, zero_comp])

/-- The inverse product charts give the inverse native chain map. -/
def roosToLimitComplex (X : ℕᵒᵖ ⥤ C) : roosComplex C X ⟶ limitComplex C X :=
  CochainComplex.ofHom (fun k => match k with
    | 0 => (sequentialCofreeLimitProductIso C X).inv
    | 1 => (sequentialCofreeSecondLimitProductIso C X).inv
    | k + 2 => 0) (fun k => by
      cases k with
      | zero =>
        simpa only [limitComplex_d_zero_one, roosComplex_d_zero_one, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
          congrArg (fun f => (sequentialCofreeLimitProductIso C X).inv ≫ f ≫
            (sequentialCofreeSecondLimitProductIso C X).inv)
            (sequentialCofreeDifference_limit_chart C X)
      | succ k => simp only [limitComplex_d_succ, roosComplex_d_succ, comp_zero, zero_comp])

/-- The actual limit complex is isomorphic to the original Roos complex, with both native maps.
-/
def limitComplexIsoRoos (X : ℕᵒᵖ ⥤ C) : limitComplex C X ≅ roosComplex C X where
  hom := limitComplexToRoos C X
  inv := roosToLimitComplex C X
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro k
    rcases k with _ | _ | k
    · exact (sequentialCofreeLimitProductIso C X).hom_inv_id
    · exact (sequentialCofreeSecondLimitProductIso C X).hom_inv_id
    · exact (isZero_limitComplex_obj_add_two C X k).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro k
    rcases k with _ | _ | k
    · exact (sequentialCofreeLimitProductIso C X).inv_hom_id
    · exact (sequentialCofreeSecondLimitProductIso C X).inv_hom_id
    · exact (isZero_zero C).eq_of_src _ _

/-- The chosen limit of the cofree stage tower is the original Roos complex. -/
def limitIsoRoos (X : ℕᵒᵖ ⥤ C) : limit (tower C X) ≅ roosComplex C X :=
  limit.isoLimitCone ⟨limitCone C X, limitConeIsLimit C X⟩ ≪≫ limitComplexIsoRoos C X

/-- The original inverse-limit-to-product map is a fork for the native Roos differential. -/
def roosLimitFork (X : ℕᵒᵖ ⥤ C) : KernelFork ((roosComplex C X).d 0 1) :=
  KernelFork.ofι (sequentialLimitToProduct X) (by
    rw [roosComplex_d_zero_one]
    exact sequentialLimitToProduct_comp_difference X)

/-- The original inverse-limit fork remains limiting in the Roos complex. -/
def roosLimitForkIsLimit (X : ℕᵒᵖ ⥤ C) : IsLimit (roosLimitFork C X) := by
  simpa only [roosLimitFork, roosComplex_d_zero_one] using
    (sequentialLimitShortComplex_exact X).fIsKernel

/-- Native cycles and the original limiting fork give degree-zero Roos homology as lim X. -/
def roosHomologyZeroIso (X : ℕᵒᵖ ⥤ C) : (roosComplex C X).homology 0 ≅ limit X :=
  (roosComplex C X).isoHomologyπ₀.symm ≪≫
    ((roosComplex C X).cyclesIsKernel 0 1
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 0 1 rfl))).conePointUniqueUpToIso
        (roosLimitForkIsLimit C X)

/-- The inverse zero-degree homology comparison retains the original inverse-limit projection.
-/
@[reassoc]
theorem roosHomologyZeroIso_inv_unit (X : ℕᵒᵖ ⥤ C) :
    (roosHomologyZeroIso C X).inv ≫ (roosComplex C X).isoHomologyπ₀.inv ≫
        (roosComplex C X).iCycles 0 = sequentialLimitToProduct X := by
  dsimp only [roosHomologyZeroIso]
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- The original lim-one quotient is a cofork for the actual Roos differential. -/
def roosQuotientCofork (X : ℕᵒᵖ ⥤ C) : CokernelCofork ((roosComplex C X).d 0 1) :=
  CokernelCofork.ofπ (sequentialLimOneπ X) (by
    rw [roosComplex_d_zero_one]
    exact sequentialDifference_comp_limOneπ X)

/-- The native original lim-one quotient has the required cokernel universal property. -/
def roosQuotientIsColimit (X : ℕᵒᵖ ⥤ C) : IsColimit (roosQuotientCofork C X) := by
  simpa only [roosQuotientCofork, roosComplex_d_zero_one, sequentialLimOneπ] using
    cokernelIsCokernel (sequentialDifference X)

/-- Since the next differential is zero, native opcycles and the original quotient give
degree-one Roos homology as the concrete original sequential lim-one. -/
def roosHomologyOneIso (X : ℕᵒᵖ ⥤ C) : (roosComplex C X).homology 1 ≅ sequentialLimOne X :=
  (roosComplex C X).isoHomologyι 1 2
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))
      (roosComplex_d_succ C X 0) ≪≫
    ((roosComplex C X).opcyclesIsCokernel 0 1
      ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk 0 1 rfl))).coconePointUniqueUpToIso
        (roosQuotientIsColimit C X)

/-- The degree-one homology comparison sends the original product class map to native lim-one π.
-/
@[reassoc]
theorem roosHomologyOneIso_original_π (X : ℕᵒᵖ ⥤ C) :
    ((roosComplex C X).iCyclesIso 1 2
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))
      (roosComplex_d_succ C X 0)).inv ≫ (roosComplex C X).homologyπ 1 ≫
        (roosHomologyOneIso C X).hom = sequentialLimOneπ X := by
  dsimp only [roosHomologyOneIso]
  simp only [Iso.trans_hom, HomologicalComplex.isoHomologyι_hom, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.iCyclesIso_inv_hom_id_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- Zero later Roos objects give zero homology in every degree at least two. -/
theorem isZero_roosHomology_add_two (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    IsZero ((roosComplex C X).homology (k + 2)) :=
  (HomologicalComplex.ExactAt.of_isZero (isZero_zero C)).isZero_homology

/-- The genuine limit of the cofree tower has the original inverse limit as degree-zero homology.
-/
def limitHomologyZeroIso (X : ℕᵒᵖ ⥤ C) : (limit (tower C X)).homology 0 ≅ limit X :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0).mapIso (limitIsoRoos C X) ≪≫
    roosHomologyZeroIso C X

/-- The genuine limit of the cofree tower has the original concrete lim-one as degree-one homology.
-/
def limitHomologyOneIso (X : ℕᵒᵖ ⥤ C) : (limit (tower C X)).homology 1 ≅ sequentialLimOne X :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 1).mapIso (limitIsoRoos C X) ≪≫
    roosHomologyOneIso C X

/-- All other nonnegative-degree homology of the genuine cofree tower limit is zero. -/
theorem isZero_limitHomology_add_two (X : ℕᵒᵖ ⥤ C) (k : ℕ) :
    IsZero ((limit (tower C X)).homology (k + 2)) :=
  IsZero.of_iso (isZero_roosHomology_add_two C X k)
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) (k + 2)).mapIso
      (limitIsoRoos C X))

end CategoryTheory.Limits.SequentialCofree
