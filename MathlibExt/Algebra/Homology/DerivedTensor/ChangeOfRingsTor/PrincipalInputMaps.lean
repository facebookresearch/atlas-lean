/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor
public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex

/-!
# Actual maps of principal projective presentations

A square `u * a = b * v` defines a map from the presentation of `R/aR`
to that of `R/bR`. Degree zero is left multiplication by `u`, degree one
is left multiplication by `v`, and later degrees are zero. The induced
quotient map is the native cokernel map of this same square.

If `a = b * c`, reduction has components `(1,c)`. The reverse inclusion
has components `(c,1)`. These are actual augmentation-compatible maps of
the existing projective presentation resolutions, with no new resolution
or comparison certificate supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace ModuleCat.DerivedTensor.Principal

variable (R : Type u) [CommRing R]

/-- The central scalar map on the regular right module is its existing
left-multiplication map. -/
lemma leftMultiplication_eq_scalar (a : R) :
    ModuleCat.RegularElement.leftMultiplication.{u, u} R a =
      (op a : Rᵐᵒᵖ) • (𝟙 (ModuleCat.RegularElement.rightRegular.{u, u} R)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact mul_comm x.down (op a)

/-- Successive regular-module maps multiply their scalars in composition order. -/
lemma leftMultiplication_comp (a b : R) :
    ModuleCat.RegularElement.leftMultiplication.{u, u} R a ≫
        ModuleCat.RegularElement.leftMultiplication.{u, u} R b =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R (b * a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change (x.down * op a) * op b = x.down * op (b * a)
  rw [op_mul, mul_assoc]

@[simp]
lemma leftMultiplication_one :
    ModuleCat.RegularElement.leftMultiplication.{u, u} R 1 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * op (1 : R) = x.down
  rw [op_one, mul_one]

/-- The principal quotient is annihilated by its presentation scalar. -/
lemma quotient_scalarMap_zero (a : R) :
    scalarMap R a (ModuleCat.RegularElement.quotient.{u, u} R a) = 0 := by
  apply (cancel_epi (cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a))).1
  rw [scalarMap, Linear.comp_smul, Category.comp_id, Category.comp_zero]
  have h := cokernel.condition (ModuleCat.RegularElement.leftMultiplication.{u, u} R a)
  rw [leftMultiplication_eq_scalar, Linear.smul_comp, Category.id_comp] at h
  exact h

/-- The scalar relation is the commuting square of the actual presentation maps. -/
lemma presentationInputSquare (a b u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    ModuleCat.RegularElement.leftMultiplication.{u, u} R a ≫
        ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀ =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁ ≫
        ModuleCat.RegularElement.leftMultiplication.{u, u} R b := by
  rw [leftMultiplication_comp, leftMultiplication_comp, h]

/-- The quotient map of a principal presentation square. -/
def quotientInputMap (a b u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    ModuleCat.RegularElement.quotient.{u, u} R a ⟶
      ModuleCat.RegularElement.quotient.{u, u} R b :=
  cokernel.map (ModuleCat.RegularElement.leftMultiplication.{u, u} R a)
    (ModuleCat.RegularElement.leftMultiplication.{u, u} R b)
    (ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁)
    (ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀)
    (presentationInputSquare R a b u₀ u₁ h)

/-- The actual quotient map retains the degree-zero scalar component. -/
@[reassoc]
lemma quotientInputMap_π (a b u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a) ≫
        quotientInputMap R a b u₀ u₁ h =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀ ≫
        cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R b) := by
  simp only [quotientInputMap, cokernel.map, cokernel.π_desc]

/-- Degree zero of the supplied projective presentation is its cokernel augmentation. -/
lemma resolution_π_f_zero (a : R) (ha : IsLeftRegular a) :
    (resolution R a ha).π.f 0 =
      cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a) := by
  change (ProjectiveResolution.presentationAugmentation
    (ModuleCat.RegularElement.sequence.{u, u} R a)).f 0 = _
  exact ProjectiveResolution.presentationAugmentation_f_zero _

/-- Components of the actual map between the two existing presentation resolutions. -/
def presentationInputComponent (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) :
    (n : ℕ) → (resolution R a ha).complex.X n ⟶ (resolution R b hb).complex.X n
  | 0 => ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀
  | 1 => ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁
  | _ + 2 => 0

/-- The scalar square supplies the actual chain-map equation; all later
components have a zero source. -/
def presentationInputComplexMap (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (resolution R a ha).complex ⟶ (resolution R b hb).complex :=
  ChainComplex.ofHom (presentationInputComponent R a b ha hb u₀ u₁) (fun n => by
    cases n with
    | zero =>
        change ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁ ≫
            (resolution R b hb).complex.d 1 0 =
          (resolution R a ha).complex.d 1 0 ≫
            ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀
        rw [ModuleCat.RegularElement.projectiveResolution_d_one_zero,
          ModuleCat.RegularElement.projectiveResolution_d_one_zero]
        exact (presentationInputSquare R a b u₀ u₁ h).symm
    | succ n =>
        exact (ModuleCat.RegularElement.projectiveResolution_isZero_above
          R a ha (n + 2) (Nat.succ_lt_succ (Nat.zero_lt_succ n))).eq_of_src _ _)

@[simp]
lemma presentationInputComplexMap_f_zero (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (presentationInputComplexMap R a b ha hb u₀ u₁ h).f 0 =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R u₀ := rfl

@[simp]
lemma presentationInputComplexMap_f_one (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (presentationInputComplexMap R a b ha hb u₀ u₁ h).f 1 =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁ := rfl

/-- The chain map and quotient map form an actual projective-resolution comparison. -/
def presentationInputHom (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    ProjectiveResolution.Hom (resolution R a ha) (resolution R b hb)
      (quotientInputMap R a b u₀ u₁ h) where
  hom := presentationInputComplexMap R a b ha hb u₀ u₁ h
  hom_f_zero_comp_π_f_zero := by
    simp only [presentationInputComplexMap_f_zero, resolution_π_f_zero,
      ChainComplex.single₀_map_f_zero]
    exact (quotientInputMap_π R a b u₀ u₁ h).symm

@[simp]
lemma presentationInputHom_hom (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (presentationInputHom R a b ha hb u₀ u₁ h).hom =
      presentationInputComplexMap R a b ha hb u₀ u₁ h := rfl

/-- The identity square induces the actual identity quotient map. -/
@[simp]
lemma quotientInputMap_id (a : R) :
    quotientInputMap R a a 1 1 (by simp) = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a))).1
  rw [quotientInputMap_π, leftMultiplication_one, Category.id_comp, Category.comp_id]

/-- Two scalar presentation squares compose as actual quotient maps. -/
lemma quotientInputMap_comp (a b d u₀ u₁ v₀ v₁ : R)
    (h : u₀ * a = b * u₁) (k : v₀ * b = d * v₁) :
    quotientInputMap R a b u₀ u₁ h ≫ quotientInputMap R b d v₀ v₁ k =
      quotientInputMap R a d (v₀ * u₀) (v₁ * u₁) (by
        calc
          (v₀ * u₀) * a = v₀ * (u₀ * a) := mul_assoc _ _ _
          _ = v₀ * (b * u₁) := by rw [h]
          _ = (v₀ * b) * u₁ := (mul_assoc _ _ _).symm
          _ = (d * v₁) * u₁ := by rw [k]
          _ = d * (v₁ * u₁) := mul_assoc _ _ _) := by
  apply (cancel_epi (cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a))).1
  rw [← Category.assoc, quotientInputMap_π, Category.assoc, quotientInputMap_π,
    ← Category.assoc, leftMultiplication_comp, quotientInputMap_π]

/-- For `a=b*c`, the ordinary quotient reduction is identity in degree zero. -/
def quotientReductionMap (a b c : R) (h : a = b * c) :
    ModuleCat.RegularElement.quotient.{u, u} R a ⟶
      ModuleCat.RegularElement.quotient.{u, u} R b :=
  quotientInputMap R a b 1 c (by simpa only [one_mul] using h)

/-- For `a=b*c`, the reverse quotient inclusion is multiplication by `c`. -/
def quotientInclusionMap (a b c : R) (h : a = b * c) :
    ModuleCat.RegularElement.quotient.{u, u} R b ⟶
      ModuleCat.RegularElement.quotient.{u, u} R a :=
  quotientInputMap R b a c 1 (by simpa only [mul_one, mul_comm c b] using h.symm)

/-- Reduction lifts to components `(1,c)` of the actual principal resolutions. -/
def presentationReductionHom (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) :
    ProjectiveResolution.Hom (resolution R a ha) (resolution R b hb)
      (quotientReductionMap R a b c h) :=
  presentationInputHom R a b ha hb 1 c (by simpa only [one_mul] using h)

/-- Inclusion lifts to components `(c,1)` of the actual principal resolutions. -/
def presentationInclusionHom (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) :
    ProjectiveResolution.Hom (resolution R b hb) (resolution R a ha)
      (quotientInclusionMap R a b c h) :=
  presentationInputHom R b a hb ha c 1 (by simpa only [mul_one, mul_comm c b] using h.symm)

@[reassoc]
lemma quotientReductionMap_π (a b c : R) (h : a = b * c) :
    cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a) ≫
        quotientReductionMap R a b c h =
      cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R b) := by
  rw [quotientReductionMap, quotientInputMap_π, leftMultiplication_one, Category.id_comp]

@[reassoc]
lemma quotientInclusionMap_π (a b c : R) (h : a = b * c) :
    cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R b) ≫
        quotientInclusionMap R a b c h =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R c ≫
        cokernel.π (ModuleCat.RegularElement.leftMultiplication.{u, u} R a) :=
  quotientInputMap_π R b a c 1 _

@[simp]
lemma presentationReductionHom_f_one (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) :
    ((presentationReductionHom R a b c ha hb h).hom).f 1 =
      ModuleCat.RegularElement.leftMultiplication.{u, u} R c := rfl

@[simp]
lemma presentationInclusionHom_f_one (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) :
    ((presentationInclusionHom R a b c ha hb h).hom).f 1 = 𝟙 _ :=
  leftMultiplication_one R

end ModuleCat.DerivedTensor.Principal
