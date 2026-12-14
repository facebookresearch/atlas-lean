/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.HomologicalComplex.KernelSectionHomotopyHomology
import Mathlib.Algebra.Homology.SingleHomology
import MathlibExt.Algebra.Homology.HomComplexSingleSourceProduct
import MathlibExt.CategoryTheory.DGAlgebraCategoryModels
import MathlibExt.CategoryTheory.DGSource.DGCochainCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic

/-!
# Original odd End products and linear coefficient maps

The identity-differential two-term complex has native raising and lowering
operators of degrees one and minus one. Its existing Main End algebra gives
their actual signed multiplication. The regular-source coordinate API forms
the outer cochains before the scalar readout and carries their differential
and target maps to the original End-complex operations.

The lowering operator is nonclosed: its differential has identity components
in both degrees. The odd product reads minus one at degree zero, while its
reverse reads zero there. Multiplication by five is a genuine linear complex
map, but mapping this product reads minus five while multiplying both mapped
factors reads zero. Thus its failure of algebra-map compatibility is proved
from actual nonzero products, rather than treated as a monoid homomorphism.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex
open CochainComplex.HomComplex.Cochain
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.SingleSourceEndOddSignCoefficients

private abbrev R := ZMod 25
private abbrev M := ModuleCat.{0} R
private abbrev H := CochainComplex M ℤ
private abbrev Z : M := ModuleCat.of R R
private abbrev I : H := (HomologicalComplex.single M (.up ℤ) 0).obj Z

local instance gradedTensor : ∀ X Y : GradedObject ℤ M, GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance tensorEmptyLeft : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance tensorEmptyRight : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance tensorTripleLeft : ∀ X Y Z : GradedObject ℤ M,
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance tensorTripleRight : ∀ X Y Z : GradedObject ℤ M,
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance tensorFour : ∀ W X Y Z : GradedObject ℤ M,
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private def level (i : ℤ) : M := if i = 0 ∨ i = 1 then Z else 0
private def step (i j : ℤ) : level i ⟶ level j :=
  if h : i = 0 ∧ j = 1 then
    eqToHom (congrArg level h.1) ≫ (𝟙 Z) ≫ eqToHom (congrArg level h.2.symm)
  else 0

private def V : H where
  X := level
  d := step
  shape i j hij := by
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      exact (hij rfl).elim
    · simp only [step, dif_neg h]
  d_comp_d' i j k _ _ := by
    by_cases hj : j = 1
    · have hj0 : j ≠ 0 := by omega
      simp [step, hj0]
    · simp [step, hj]

private lemma V_d01 : V.d 0 1 = (𝟙 Z) := by simp [V, step]

private abbrev A : H := MathlibExt.DGSource.dgHomComplex R V V
private instance endMonoid : MonObj A := (endomorphismAlgebra (k := R) V).mon
private instance unitComonoid : ComonObj I := ComonObj.instTensorUnit H

private def upper : A.X 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) (𝟙 Z) 1
private def lower : A.X (-1) :=
  HomComplex.Cochain.single (p := 1) (q := 0) (𝟙 Z) (-1)
private def diagonalUnit : A.X 0 :=
  HomComplex.Cochain.single (p := 1) (q := 1) (𝟙 Z) 0 +
    HomComplex.Cochain.single (p := 0) (q := 0) (𝟙 Z) 0

private def read0 (z : A.X 0) : R := (z.v 0 0 rfl).hom (1 : R)
private def read1 (z : A.X 0) : R := (z.v 1 1 rfl).hom (1 : R)

private lemma read0_smul (a : R) (z : A.X 0) : read0 (a • z) = a * read0 z := rfl
private lemma read0_neg (z : A.X 0) : read0 (-z) = -read0 z := rfl
private lemma diagonalUnit_read0 : read0 diagonalUnit = 1 := by
  simp [read0, diagonalUnit, HomComplex.Cochain.single]
private lemma diagonalUnit_read1 : read1 diagonalUnit = 1 := by
  simp [read1, diagonalUnit, HomComplex.Cochain.single]

private lemma lower_differential : (A.d (-1) 0).hom lower = diagonalUnit := by
  change MathlibExt.DGSource.dgDifferential R (-1) lower = diagonalUnit
  rw [MathlibExt.DGSource.dgDifferential_linearHomComplex, lower,
    HomComplex.Cochain.δ_single (K := V) (L := V) (p := 1) (q := 0)
      (𝟙 Z) (-1) 0 (by decide) 0 1 rfl rfl]
  simp only [V_d01, Category.comp_id, Category.id_comp, Int.negOnePow_zero,
    one_smul, diagonalUnit]

private lemma upper_lower_read0 (a b : R) :
    read0 (MathlibExt.DGSource.dgComp R (a • upper) (b • lower) rfl) = -(a * b) := by
  rw [read0, MathlibExt.DGSource.dgComp_v R (a • upper) (b • lower) rfl
    0 1 0 rfl (by decide)]
  have hs : ((1 : ℤ) * (-1)).negOnePow = (-1 : ℤˣ) := by decide
  rw [hs]
  simp [upper, lower, HomComplex.Cochain.single, Units.neg_smul,
    HomComplex.Cochain.smul_v, ModuleCat.comp_apply, mul_comm]

private lemma lower_upper_read0 :
    read0 (MathlibExt.DGSource.dgComp R lower upper rfl) = 0 := by
  have h := congrArg (fun f : V.X 0 ⟶ V.X 0 => f.hom (1 : R))
    (MathlibExt.DGSource.dgComp_v R lower upper rfl
      0 (-1) 0 (by decide) (by decide))
  simpa [read0, upper, lower, HomComplex.Cochain.single] using h

private def point {n : ℤ} (x : A.X n) : HomComplex.Cochain I A n :=
  (singleSourceTermLinearEquiv R A n).symm x

private lemma point_read {n : ℤ} (x : A.X n) :
    singleSourceTermLinearEquiv R A n (point x) = x :=
  (singleSourceTermLinearEquiv R A n).apply_symm_apply x

private lemma point_product {m n : ℤ} (f : HomComplex.Cochain I A m)
    (g : HomComplex.Cochain I A n) :
    singleSourceTermLinearEquiv R A (m + n) (conv f g) =
      MathlibExt.DGSource.dgComp R (singleSourceTermLinearEquiv R A m f)
        (singleSourceTermLinearEquiv R A n g) rfl := by
  rw [singleSourceTermLinearEquiv_conv]
  change multiplyHomogeneous (endomorphismAlgebra (k := R) V)
      (singleSourceTermLinearEquiv R A m f) (singleSourceTermLinearEquiv R A n g) rfl = _
  exact endomorphism_multiply V _ _ rfl

private def five : A ⟶ A := (5 : R) • 𝟙 A
private def minus : A ⟶ A := -(𝟙 A)

private lemma read_five {n : ℤ} (f : HomComplex.Cochain I A n) :
    singleSourceTermLinearEquiv R A n (f.comp (ofHom five) (add_zero n)) =
      (5 : R) • singleSourceTermLinearEquiv R A n f := by
  change singleSourceTermLinearEquiv R A n (f.comp (ofHom five) (add_zero n)) =
    (five.f n).hom (singleSourceTermLinearEquiv R A n f)
  exact singleSourceTermLinearEquiv_comp_ofHom R five n f

private lemma read_minus {n : ℤ} (f : HomComplex.Cochain I A n) :
    singleSourceTermLinearEquiv R A n (f.comp (ofHom minus) (add_zero n)) =
      -singleSourceTermLinearEquiv R A n f := by
  change singleSourceTermLinearEquiv R A n (f.comp (ofHom minus) (add_zero n)) =
    (minus.f n).hom (singleSourceTermLinearEquiv R A n f)
  exact singleSourceTermLinearEquiv_comp_ofHom R minus n f

private lemma point_lower_differential :
    singleSourceTermLinearEquiv R A 0 (HomComplex.δ (-1) 0 (point lower)) =
      diagonalUnit := by
  rw [singleSourceTermLinearEquiv_δ, point_read]
  exact lower_differential

private lemma signed_lower_differential :
    singleSourceTermLinearEquiv R A 0
        (HomComplex.δ (-1) 0 ((point lower).comp (ofHom minus) (add_zero (-1)))) =
      -diagonalUnit := by
  rw [singleSourceTermLinearEquiv_δ, read_minus, point_read,
    map_neg, lower_differential]

private lemma five_lower_differential :
    singleSourceTermLinearEquiv R A 0
        (HomComplex.δ (-1) 0 ((point lower).comp (ofHom five) (add_zero (-1)))) =
      (5 : R) • diagonalUnit := by
  rw [singleSourceTermLinearEquiv_δ, read_five, point_read,
    map_smul, lower_differential]

private lemma product_read :
    read0 (singleSourceTermLinearEquiv R A 0 (conv (point upper) (point lower))) = -1 := by
  rw [point_product, point_read, point_read]
  simpa only [one_smul, mul_one] using upper_lower_read0 (1 : R) (1 : R)

private lemma reverse_product_read :
    read0 (singleSourceTermLinearEquiv R A 0 (conv (point lower) (point upper))) = 0 := by
  rw [point_product, point_read, point_read]
  exact lower_upper_read0

private lemma mapped_product_read :
    read0 (singleSourceTermLinearEquiv R A 0
      ((conv (point upper) (point lower)).comp (ofHom five) (add_zero 0))) = -5 := by
  rw [read_five, read0_smul, product_read]
  ring

private lemma product_mapped_factors_read :
    read0 (singleSourceTermLinearEquiv R A 0
      (conv ((point upper).comp (ofHom five) (add_zero 1))
        ((point lower).comp (ofHom five) (add_zero (-1))))) = 0 := by
  rw [point_product, read_five, read_five, point_read, point_read]
  have h := upper_lower_read0 (5 : R) (5 : R)
  norm_num at h
  exact h

private lemma five_not_mon_hom : ¬ IsMonHom five := by
  intro h
  letI : IsMonHom five := h
  have hc := congrArg (fun f : HomComplex.Cochain I A 0 =>
    read0 (singleSourceTermLinearEquiv R A 0 f))
      (conv_postcomp (point upper) (point lower) five)
  rw [mapped_product_read, product_mapped_factors_read] at hc
  norm_num at hc

private lemma coordinate_zero :
    read0 (singleSourceTermLinearEquiv R A 0 (0 : HomComplex.Cochain I A 0)) = 0 := by
  simp [read0]

private lemma original_differential_ne_zero : HomComplex.δ (-1) 0 (point lower) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : HomComplex.Cochain I A 0 =>
    read0 (singleSourceTermLinearEquiv R A 0 f)) h
  rw [point_lower_differential, diagonalUnit_read0, coordinate_zero] at hc
  norm_num at hc

private lemma original_odd_product_ne_zero : conv (point upper) (point lower) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : HomComplex.Cochain I A 0 =>
    read0 (singleSourceTermLinearEquiv R A 0 f)) h
  rw [product_read, coordinate_zero] at hc
  norm_num at hc

example : read0 (singleSourceTermLinearEquiv R A 0
    (HomComplex.δ (-1) 0 (point lower))) = 1 := by
  rw [point_lower_differential, diagonalUnit_read0]

example : read1 (singleSourceTermLinearEquiv R A 0
    (HomComplex.δ (-1) 0 (point lower))) = 1 := by
  rw [point_lower_differential, diagonalUnit_read1]

example : read0 (singleSourceTermLinearEquiv R A 0
    (HomComplex.δ (-1) 0 ((point lower).comp (ofHom minus) (add_zero (-1))))) = -1 := by
  rw [signed_lower_differential, read0_neg, diagonalUnit_read0]

example : read0 (singleSourceTermLinearEquiv R A 0
    (HomComplex.δ (-1) 0 ((point lower).comp (ofHom five) (add_zero (-1))))) = 5 := by
  rw [five_lower_differential, read0_smul, diagonalUnit_read0, mul_one]

example : read0 (singleSourceTermLinearEquiv R A 0
    (conv (point upper) (point lower))) = -1 := product_read

example : read0 (singleSourceTermLinearEquiv R A 0
    (conv (point lower) (point upper))) = 0 := reverse_product_read

example : read0 (singleSourceTermLinearEquiv R A 0
    ((conv (point upper) (point lower)).comp (ofHom five) (add_zero 0))) = -5 :=
  mapped_product_read

example : read0 (singleSourceTermLinearEquiv R A 0
    (conv ((point upper).comp (ofHom five) (add_zero 1))
      ((point lower).comp (ofHom five) (add_zero (-1))))) = 0 := product_mapped_factors_read

example : ¬ IsMonHom five := five_not_mon_hom

example : HomComplex.δ (-1) 0 (point lower) ≠ 0 := original_differential_ne_zero

example : conv (point upper) (point lower) ≠ 0 := original_odd_product_ne_zero

example : read0 (singleSourceTermLinearEquiv R A 0
    (conv (point upper) (point lower))) ≠ (1 : R) := by
  rw [product_read]
  norm_num

example : read0 (singleSourceTermLinearEquiv R A 0
    (HomComplex.δ (-1) 0 ((point lower).comp (ofHom minus) (add_zero (-1))))) ≠
      read0 (singleSourceTermLinearEquiv R A 0
        (HomComplex.δ (-1) 0 (point lower))) := by
  rw [signed_lower_differential, read0_neg, diagonalUnit_read0,
    point_lower_differential, diagonalUnit_read0]
  norm_num


/- The original nonclosed End lowering operator supplies the actual
null-homotopic coefficient correction; the single summand supplies a
nonzero homology class before either kernel reader is applied. -/

private def boundaryChiCocycle : HomComplex.Cocycle I A 0 :=
  HomComplex.Cocycle.mk (HomComplex.δ (-1) 0 (point lower)) 1 rfl
    (HomComplex.δ_δ (-1) 0 1 (point lower))

private def boundaryChi : I ⟶ A := HomComplex.Cocycle.homOf boundaryChiCocycle

private lemma boundaryChi_ofHom :
    ofHom boundaryChi = HomComplex.δ (-1) 0 (point lower) :=
  HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe boundaryChiCocycle

private def boundaryChiHomotopy : Homotopy (0 : I ⟶ A) boundaryChi :=
  (HomComplex.Cochain.equivHomotopy 0 boundaryChi).symm
    ⟨-point lower, by
      simp only [ofHom_zero, HomComplex.δ_neg, boundaryChi_ofHom, neg_add_cancel]⟩

private lemma boundaryChi_ne_zero : boundaryChi ≠ 0 := by
  intro h
  have hc := congrArg ofHom h
  rw [boundaryChi_ofHom, ofHom_zero] at hc
  exact original_differential_ne_zero hc

private abbrev extension : H := I ⊞ A
private def firstCoefficient : extension ⟶ A := biprod.snd
private def secondCoefficient : extension ⟶ A := firstCoefficient + biprod.fst ≫ boundaryChi
private def commonSection : A ⟶ extension := biprod.inr

private lemma firstSection : commonSection ≫ firstCoefficient = 𝟙 A := by
  simp only [commonSection, firstCoefficient, biprod.inr_snd]

private lemma secondSection : commonSection ≫ secondCoefficient = 𝟙 A := by
  simp [commonSection, secondCoefficient, firstCoefficient, Category.assoc]

private def coefficientHomotopy : Homotopy firstCoefficient secondCoefficient := by
  simpa only [secondCoefficient, comp_zero, add_zero] using
    (Homotopy.refl firstCoefficient).add (boundaryChiHomotopy.compLeft biprod.fst)

private lemma coefficients_distinct : firstCoefficient ≠ secondCoefficient := by
  intro h
  have hc := congrArg (fun m : extension ⟶ A => (biprod.inl : I ⟶ extension) ≫ m) h
  have hzero : (0 : I ⟶ A) = boundaryChi := by
    simpa [firstCoefficient, secondCoefficient, Category.assoc] using hc
  exact boundaryChi_ne_zero hzero.symm

private def firstKernelIn : I ⟶ kernel firstCoefficient :=
  kernel.lift firstCoefficient biprod.inl (by simp [firstCoefficient])

private def firstProjection : kernel firstCoefficient ⟶ I :=
  kernel.ι firstCoefficient ≫ biprod.fst

private def secondProjection : kernel secondCoefficient ⟶ I :=
  kernel.ι secondCoefficient ≫ biprod.fst

private def secondEndProjection : kernel secondCoefficient ⟶ A :=
  kernel.ι secondCoefficient ≫ biprod.snd

private def originalTransfer : kernel firstCoefficient ⟶ kernel secondCoefficient :=
  kernelSectionTransfer firstCoefficient secondCoefficient commonSection secondSection

private lemma firstKernelIn_projection : firstKernelIn ≫ firstProjection = 𝟙 I := by
  dsimp only [firstKernelIn, firstProjection]
  rw [← Category.assoc, kernel.lift_ι, biprod.inl_fst]

private lemma originalTransfer_projection :
    originalTransfer ≫ secondProjection = firstProjection := by
  dsimp only [originalTransfer, secondProjection, firstProjection, commonSection]
  rw [← Category.assoc, kernelSectionTransfer_ι, Preadditive.sub_comp,
    Category.assoc, Category.assoc, biprod.inr_fst, comp_zero, sub_zero]

private lemma originalTransfer_endProjection :
    firstKernelIn ≫ originalTransfer ≫ secondEndProjection = -boundaryChi := by
  dsimp only [originalTransfer, secondEndProjection, commonSection]
  rw [kernelSectionTransfer_ι_assoc, Preadditive.sub_comp, Preadditive.comp_sub]
  simp [firstKernelIn, firstCoefficient, secondCoefficient, Category.assoc]

private abbrev singleChart : I.homology 0 ≅ Z := singleObjHomologySelfIso (.up ℤ) 0 Z
private abbrev sourceZeroChart : I.X 0 ≅ Z := singleObjXSelf (.up ℤ) 0 Z

private def originalSingleCycle : Z ⟶ I.cycles 0 :=
  I.liftCycles sourceZeroChart.inv 1 ((ComplexShape.up ℤ).next_eq' rfl)
    (by simp only [single_obj_d, comp_zero])

private def originalFirstCycle : Z ⟶ (kernel firstCoefficient).cycles 0 :=
  originalSingleCycle ≫ cyclesMap firstKernelIn 0

private def originalSecondCycle : Z ⟶ (kernel secondCoefficient).cycles 0 :=
  originalFirstCycle ≫ cyclesMap originalTransfer 0

private def firstClass : (kernel firstCoefficient).homology 0 :=
  (originalFirstCycle ≫ (kernel firstCoefficient).homologyπ 0).hom (1 : R)

private def secondClass : (kernel secondCoefficient).homology 0 :=
  (originalSecondCycle ≫ (kernel secondCoefficient).homologyπ 0).hom (1 : R)

private def firstReaderHom : (kernel firstCoefficient).homology 0 ⟶ Z :=
  homologyMap firstProjection 0 ≫ singleChart.hom

private def secondReaderHom : (kernel secondCoefficient).homology 0 ⟶ Z :=
  homologyMap secondProjection 0 ≫ singleChart.hom

private def firstReader (x : (kernel firstCoefficient).homology 0) : R := firstReaderHom.hom x
private def secondReader (x : (kernel secondCoefficient).homology 0) : R := secondReaderHom.hom x

private lemma originalSingleCycle_read :
    originalSingleCycle ≫ I.homologyπ 0 ≫ singleChart.hom = 𝟙 Z := by
  dsimp only [originalSingleCycle]
  rw [homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom,
    ← Category.assoc, liftCycles_i, Iso.inv_hom_id]

private lemma firstClass_read : firstReader firstClass = 1 := by
  have hm : originalFirstCycle ≫ (kernel firstCoefficient).homologyπ 0 ≫
      homologyMap firstProjection 0 ≫ singleChart.hom = 𝟙 Z := by
    dsimp only [originalFirstCycle]
    rw [Category.assoc, ← homologyπ_naturality_assoc, ← homologyMap_comp_assoc,
      firstKernelIn_projection, homologyMap_id, Category.id_comp]
    exact originalSingleCycle_read
  have hv := congrArg (fun m : Z ⟶ Z => m.hom (1 : R)) hm
  change firstReader firstClass = 1 at hv
  exact hv

private lemma secondClass_eq : secondClass = (homologyMap originalTransfer 0).hom firstClass := by
  have hm : originalSecondCycle ≫ (kernel secondCoefficient).homologyπ 0 =
      originalFirstCycle ≫ (kernel firstCoefficient).homologyπ 0 ≫
        homologyMap originalTransfer 0 := by
    dsimp only [originalSecondCycle]
    rw [Category.assoc, homologyπ_naturality]
  have hv := congrArg (fun m : Z ⟶ (kernel secondCoefficient).homology 0 => m.hom (1 : R)) hm
  change secondClass = (homologyMap originalTransfer 0).hom firstClass at hv
  exact hv

private lemma transfer_read (x : (kernel firstCoefficient).homology 0) :
    secondReader ((homologyMap originalTransfer 0).hom x) = firstReader x := by
  have hm : homologyMap originalTransfer 0 ≫ secondReaderHom = firstReaderHom := by
    dsimp only [secondReaderHom, firstReaderHom]
    rw [← homologyMap_comp_assoc, originalTransfer_projection]
  have hv := congrArg (fun m : (kernel firstCoefficient).homology 0 ⟶ Z => m.hom x) hm
  change secondReader ((homologyMap originalTransfer 0).hom x) = firstReader x at hv
  exact hv

private lemma secondClass_read : secondReader secondClass = 1 := by
  rw [secondClass_eq, transfer_read, firstClass_read]

private lemma secondClass_ne_zero : secondClass ≠ 0 := by
  intro h
  have hh := secondClass_read
  rw [h] at hh
  simp only [secondReader, map_zero] at hh
  norm_num at hh

private lemma originalTransfer_ne_zero : originalTransfer ≠ 0 := by
  intro h
  have hc := secondClass_eq
  rw [h, homologyMap_zero] at hc
  change secondClass = 0 at hc
  exact secondClass_ne_zero hc

private lemma originalTransfer_homology_isIso : IsIso (homologyMap originalTransfer 0) :=
  isIso_homologyMap_kernelSectionTransfer firstCoefficient secondCoefficient
    commonSection commonSection firstSection secondSection coefficientHomotopy 0

private def originalSourceValue : I.X 0 := sourceZeroChart.inv.hom (1 : R)
private def originalKernelValue : (kernel firstCoefficient).X 0 :=
  (firstKernelIn.f 0).hom originalSourceValue
private def transferredKernelValue : (kernel secondCoefficient).X 0 :=
  (originalTransfer.f 0).hom originalKernelValue
private def endCorrectionReader (x : (kernel secondCoefficient).X 0) : R :=
  read0 ((secondEndProjection.f 0).hom x)

private lemma boundaryChi_read0 : read0 ((boundaryChi.f 0).hom originalSourceValue) = 1 := by
  have hc := congrArg read0 point_lower_differential
  rw [← boundaryChi_ofHom] at hc
  rw [singleSourceTermLinearEquiv_apply, singleSourceTermIntLinearEquiv_apply, ofHom_v] at hc
  change read0 ((boundaryChi.f 0).hom originalSourceValue) = read0 diagonalUnit at hc
  rw [diagonalUnit_read0] at hc
  exact hc

private lemma transferredKernelValue_end_read :
    endCorrectionReader transferredKernelValue = -1 := by
  have hc := congrArg (fun m : I ⟶ A => read0 ((m.f 0).hom originalSourceValue))
    originalTransfer_endProjection
  change endCorrectionReader transferredKernelValue =
    read0 (-((boundaryChi.f 0).hom originalSourceValue)) at hc
  rw [read0_neg, boundaryChi_read0] at hc
  exact hc

private lemma firstReader_smul (a : R) (x : (kernel firstCoefficient).homology 0) :
    firstReader (a • x) = a * firstReader x := firstReaderHom.hom.map_smul a x

example : firstCoefficient ≠ secondCoefficient := coefficients_distinct
example : commonSection ≫ secondCoefficient = 𝟙 A := secondSection
example : firstReader firstClass = 1 := firstClass_read
example : secondReader secondClass = 1 := secondClass_read
example : secondClass ≠ 0 := secondClass_ne_zero
example : originalTransfer ≠ 0 := originalTransfer_ne_zero
example : IsIso (homologyMap originalTransfer 0) := originalTransfer_homology_isIso
example : endCorrectionReader transferredKernelValue = -1 := transferredKernelValue_end_read

example : firstReader ((5 : R) • firstClass) = 5 := by
  rw [firstReader_smul, firstClass_read, mul_one]

example : secondReader ((homologyMap originalTransfer 0).hom ((5 : R) • firstClass)) = 5 := by
  rw [transfer_read, firstReader_smul, firstClass_read, mul_one]

example : (5 : R) • firstClass ≠ 0 := by
  intro h
  have hh : firstReader ((5 : R) • firstClass) = 5 := by
    rw [firstReader_smul, firstClass_read, mul_one]
  rw [h] at hh
  simp only [firstReader, map_zero] at hh
  norm_num at hh

example : secondReader ((homologyMap originalTransfer 0).hom
    ((5 : R) • ((5 : R) • firstClass))) = 0 := by
  rw [transfer_read, firstReader_smul, firstReader_smul, firstClass_read]
  norm_num

end MathlibExtTest.SingleSourceEndOddSignCoefficients
