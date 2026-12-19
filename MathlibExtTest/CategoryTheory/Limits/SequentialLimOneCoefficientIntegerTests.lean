/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOnePreservation
import MathlibExt.Algebra.Homology.ShortComplex.BoundaryQuotientSequence
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Integer coefficients and original quotient projections

Integer multiples of the identity give natural transformations of the
identity functor on abelian groups. On a constant integer tower they obey
the original lim¹ projection laws and the coefficient unit/composition laws.

For the identity/zero integer row, quotienting by the nonzero boundary
`6 · id` gives actual native cokernel classes. Integer reduction to `ZMod 6`
detects the class of `1`, the nonzero coefficient maps `2` and `3`, and the
negative and zero controls. Their composite is killed by the original
boundary. These are boundary-quotient classes, with no nonzero lim¹ claim.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

namespace SequentialLimOneCoefficientIntegerTests

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Z : Ab := AddCommGrpCat.of ℤ

private def coefficient (r : ℤ) : 𝟭 Ab ⟶ 𝟭 Ab where
  app M := r • 𝟙 M
  naturality M N f := by
    simp only [Functor.id_map, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

private theorem coefficient_one : coefficient 1 = 𝟙 (𝟭 Ab) := by
  apply NatTrans.ext
  funext M
  change (1 : ℤ) • (𝟙 M) = 𝟙 M
  simp only [one_smul]

private theorem coefficient_comp (r s : ℤ) :
    coefficient r ≫ coefficient s = coefficient (r * s) := by
  apply NatTrans.ext
  funext M
  change (r • (𝟙 M)) ≫ (s • (𝟙 M)) = (r * s) • (𝟙 M)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul]

private theorem coefficient_apply (r : ℤ) (M : Ab) (x : M) :
    (coefficient r).app M x = r • x := by
  change (r • AddMonoidHom.id M) x = r • x
  rfl

private def integerTower : ℕᵒᵖ ⥤ Ab := (Functor.const ℕᵒᵖ).obj Z

example :
    (𝟭 Ab).map (sequentialLimOneπ integerTower) ≫
        (sequentialLimOnePreservedIso (𝟭 Ab) integerTower).hom =
      piComparison (𝟭 Ab) (fun n : ℕ => integerTower.obj (op n)) ≫
        sequentialLimOneπ (integerTower ⋙ 𝟭 Ab) :=
  sequentialLimOnePreservedIso_π (𝟭 Ab) integerTower

example :
    piComparison (𝟭 Ab) (fun n : ℕ => integerTower.obj (op n)) ≫
        sequentialLimOneπ (integerTower ⋙ 𝟭 Ab) ≫
        (sequentialLimOnePreservedIso (𝟭 Ab) integerTower).inv =
      (𝟭 Ab).map (sequentialLimOneπ integerTower) :=
  sequentialLimOnePreservedIso_π_inv (𝟭 Ab) integerTower

example (r : ℤ) :
    (coefficient r).app (sequentialLimOne integerTower) ≫
        (sequentialLimOnePreservedIso (𝟭 Ab) integerTower).hom =
      (sequentialLimOnePreservedIso (𝟭 Ab) integerTower).hom ≫
        sequentialLimOneMap (whiskerLeft integerTower (coefficient r)) :=
  sequentialLimOnePreservedIso_coefficient (𝟭 Ab) (𝟭 Ab) (coefficient r) integerTower

example : sequentialLimOneMap (whiskerLeft integerTower (coefficient 1)) =
    𝟙 (sequentialLimOne (integerTower ⋙ 𝟭 Ab)) := by
  rw [coefficient_one, whiskerLeft_id', sequentialLimOneMap_id]

example :
    sequentialLimOneMap (whiskerLeft integerTower (coefficient 2)) ≫
        sequentialLimOneMap (whiskerLeft integerTower (coefficient 3)) =
      sequentialLimOneMap (whiskerLeft integerTower (coefficient 6)) := by
  rw [← sequentialLimOneMap_comp, ← whiskerLeft_comp, coefficient_comp]
  norm_num

private def integerRow : ShortComplex Ab :=
  ShortComplex.mk (𝟙 Z) (0 : Z ⟶ 0) (by simp)

private def boundary : Z ⟶ Z := (coefficient 6).app Z

private def rowCoefficient (r : ℤ) : integerRow ⟶ integerRow where
  τ₁ := (coefficient r).app integerRow.X₁
  τ₂ := (coefficient r).app integerRow.X₂
  τ₃ := (coefficient r).app integerRow.X₃
  comm₁₂ := ((coefficient r).naturality integerRow.f).symm
  comm₂₃ := ((coefficient r).naturality integerRow.g).symm

private theorem rowCoefficient_one : rowCoefficient 1 = 𝟙 integerRow := by
  apply ShortComplex.hom_ext
  all_goals
    change (coefficient 1).app _ = 𝟙 _
    exact congr_app coefficient_one _

private theorem rowCoefficient_comp (r s : ℤ) :
    rowCoefficient r ≫ rowCoefficient s = rowCoefficient (r * s) := by
  apply ShortComplex.hom_ext
  all_goals
    change (coefficient r).app _ ≫ (coefficient s).app _ = (coefficient (r * s)).app _
    exact congr_app (coefficient_comp r s) _

private def quotient : ShortComplex Ab :=
  ShortComplex.boundaryQuotientSequence integerRow boundary

private def quotientCoefficient (r : ℤ) : quotient ⟶ quotient :=
  ShortComplex.boundaryQuotientSequenceMap (rowCoefficient r) boundary boundary
    ((coefficient r).app Z) ((coefficient r).naturality boundary)

private theorem quotientCoefficient_π (r : ℤ) :
    cokernel.π boundary ≫ (quotientCoefficient r).τ₁ =
      (coefficient r).app Z ≫ cokernel.π boundary := by
  simpa only [quotientCoefficient, rowCoefficient] using
    ShortComplex.boundaryQuotientSequenceMap_π_τ₁ (rowCoefficient r) boundary boundary
      ((coefficient r).app Z) ((coefficient r).naturality boundary)

private theorem quotientCoefficient_comp (r s : ℤ) :
    quotientCoefficient (r * s) = quotientCoefficient r ≫ quotientCoefficient s := by
  have hb : (coefficient r).app Z ≫ (coefficient s).app Z =
      (coefficient (r * s)).app Z := congr_app (coefficient_comp r s) Z
  simpa only [quotientCoefficient, rowCoefficient_comp, hb] using
    ShortComplex.boundaryQuotientSequenceMap_comp (rowCoefficient r) (rowCoefficient s)
      boundary boundary boundary ((coefficient r).app Z) ((coefficient s).app Z)
      ((coefficient r).naturality boundary) ((coefficient s).naturality boundary)

private abbrev ZSix : Ab := AddCommGrpCat.of (ZMod 6)

private def reduction : Z ⟶ ZSix := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 6))

private def detector : cokernel boundary ⟶ ZSix :=
  cokernel.desc boundary reduction (by
    apply AddCommGrpCat.ext
    intro x
    change Int.castAddHom (ZMod 6) ((6 : ℤ) • x) = 0
    rw [map_zsmul]
    norm_num [zsmul_eq_mul])

private theorem detector_π : cokernel.π boundary ≫ detector = reduction :=
  cokernel.π_desc _ _ _

private theorem detector_class (x : ℤ) :
    detector ((cokernel.π boundary) x) = (x : ZMod 6) := by
  have h := congrArg (fun f : Z ⟶ ZSix => f x) detector_π
  simpa only [AddCommGrpCat.comp_apply] using h

private def classOne : cokernel boundary := (cokernel.π boundary) (1 : ℤ)

private theorem detector_coefficient (r : ℤ) :
    detector ((quotientCoefficient r).τ₁ classOne) = (r : ZMod 6) := by
  have h := congrArg (fun f : Z ⟶ cokernel boundary => f (1 : ℤ))
    (quotientCoefficient_π r)
  have h' : (quotientCoefficient r).τ₁ classOne =
      (cokernel.π boundary) ((coefficient r).app Z (1 : ℤ)) := by
    simpa only [quotientCoefficient, classOne, rowCoefficient, AddCommGrpCat.comp_apply] using h
  rw [h', detector_class, coefficient_apply]
  simp [zsmul_eq_mul]

private theorem quotientCoefficient_ne_zero (r : ℤ) (hr : (r : ZMod 6) ≠ 0) :
    (quotientCoefficient r).τ₁ ≠ 0 := by
  intro h
  apply hr
  calc
    (r : ZMod 6) = detector ((quotientCoefficient r).τ₁ classOne) :=
      (detector_coefficient r).symm
    _ = 0 := by
      rw [h]
      change detector 0 = 0
      exact detector.hom.map_zero

example : detector classOne = (1 : ZMod 6) := detector_class 1

example : classOne ≠ 0 := by
  intro h
  have hd : detector classOne = (1 : ZMod 6) := detector_class 1
  have hz : detector (0 : cokernel boundary) = 0 := detector.hom.map_zero
  rw [h, hz] at hd
  exact (by decide : (0 : ZMod 6) ≠ 1) hd

example : (quotientCoefficient 2).τ₁ ≠ 0 := quotientCoefficient_ne_zero 2 (by decide)

example : (quotientCoefficient 3).τ₁ ≠ 0 := quotientCoefficient_ne_zero 3 (by decide)

example : detector ((quotientCoefficient (-2)).τ₁ classOne) = (4 : ZMod 6) := by
  rw [detector_coefficient]
  decide

example : (quotientCoefficient 1) = 𝟙 quotient := by
  simpa [quotientCoefficient, rowCoefficient_one, coefficient] using
    ShortComplex.boundaryQuotientSequenceMap_id integerRow boundary

example : (quotientCoefficient 0).τ₁ = 0 := by
  apply (cancel_epi (cokernel.π boundary)).1
  rw [quotientCoefficient_π]
  simp [quotientCoefficient, rowCoefficient, coefficient]

private theorem quotientCoefficient_six_zero : (quotientCoefficient 6).τ₁ = 0 := by
  apply (cancel_epi (cokernel.π boundary)).1
  rw [quotientCoefficient_π]
  change boundary ≫ cokernel.π boundary = cokernel.π boundary ≫ 0
  simp only [cokernel.condition, comp_zero]

example : (quotientCoefficient 2 ≫ quotientCoefficient 3).τ₁ = 0 := by
  rw [← quotientCoefficient_comp]
  simpa only [show (2 : ℤ) * 3 = 6 by norm_num] using quotientCoefficient_six_zero

example : cokernel.π (boundary ≫ integerRow.f) ≫ (quotientCoefficient 3).τ₂ =
    (coefficient 3).app Z ≫ cokernel.π (boundary ≫ integerRow.f) := by
  simpa only [quotientCoefficient, rowCoefficient] using
    ShortComplex.boundaryQuotientSequenceMap_π_τ₂ (rowCoefficient 3) boundary boundary
      ((coefficient 3).app Z) ((coefficient 3).naturality boundary)

example : cokernel.π (boundary ≫ integerRow.f) ≫ quotient.g = integerRow.g :=
  ShortComplex.boundaryQuotientSequence_π_g integerRow boundary

end SequentialLimOneCoefficientIntegerTests
