/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesNormalizedBoundary
import MathlibExt.Algebra.Homology.Hochschild.HomologyZero
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# A nonflat characteristic-two polynomial comparison

The algebra is (ℤ/2)[T] over ℤ. The original unit contraction has a nonzero
square correction on an actual positive-column polynomial word, so the two
comparison maps are homotopy inverses rather than strict inverses.

The odd-column norm projects to the actual Connes operator. Its normalized
degree-one value is the actual signed shuffle with a nonzero coefficient readout.
The canonical periodicity map has a nonzero readout on a genuine characteristic-two
cycle. Algebra squaring and ground-coefficient translation exercise the actual
resolved comparison, without an algebra or coefficient flatness premise.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidalCategory

namespace ModuleCat.Algebra.Hochschild.CyclicConnesCharacteristicTwoTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev L := CyclicConnes.regularMixed ℤ A
private abbrev R := CyclicConnes.regularTotal ℤ A
private abbrev C := CyclicConnes.alternatingTotal ℤ A
private abbrev V := quotientCarrier ℤ A

local instance : MonoidalCategoryStruct (ModuleCat ℤ) :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℤ)
local instance : MonoidalCategory (ModuleCat ℤ) :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℤ)
local instance : MonoidalPreadditive (ModuleCat ℤ) :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℤ)
local instance : MonoidalLinear ℤ (ModuleCat ℤ) :=
  ModuleCat.UniverseTensor.monoidalLinear.{0, 0} (R := ℤ)
local instance (K L : ChainComplex (ModuleCat ℤ) ℕ) : HomologicalComplex.HasTensor K L :=
  HomologicalComplex₂.hasTotalDownNat _

private def word0 (a : A) : NonUnital.chainLevel ℤ A A 0 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def word1 (a b : A) : NonUnital.chainLevel ℤ A A 1 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)
private def word2 (a b c : A) : NonUnital.chainLevel ℤ A A 2 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons b (fun _ : Fin 1 => c))

example : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun a : A => (2 : ℤ) • a) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : A) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

private def coeff (n : ℕ) : A →ₗ[ℤ] F := (Polynomial.lcoeff F n).restrictScalars ℤ
private def rawTailReader : TensorPower ℤ 2 A →ₗ[ℤ] F :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) F).compLinearMap
    (Fin.cases (coeff 0) (fun _ : Fin 1 => coeff 1)))
private def rawReader2 : NonUnital.chainLevel ℤ A A 2 →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map (coeff 0) rawTailReader)
private def rawReader0 : NonUnital.chainLevel ℤ A A 0 →ₗ[ℤ] F :=
  (coeff 0).comp (zeroEquiv ℤ A A).toLinearMap

private theorem rawReader2_word (a b c : A) :
    rawReader2 (word2 a b c) = a.coeff 0 * (b.coeff 0 * c.coeff 1) := by
  simp [rawReader2, rawTailReader, word2, coeff, Fin.prod_univ_two]

private def reader2 : R.X 2 ⟶ ModuleCat.of ℤ F :=
  L.connesBicomplex.totalDesc (fun p q h =>
    if hp : p = 0 then by
      subst p
      have hq : q = 2 := by omega
      subst q
      exact (L.connesDoubleData.objIso 0 2 (by omega)).hom ≫ ModuleCat.ofHom rawReader2
    else 0)

private def reader0 : R.X 0 ⟶ ModuleCat.of ℤ F :=
  L.connesBicomplex.totalDesc (fun p q h => by
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact (L.connesDoubleData.objIso 0 0 (by omega)).hom ≫ ModuleCat.ofHom rawReader0)

private theorem reader2_first_column (x : NonUnital.chainLevel ℤ A A 2) :
    reader2.hom ((CyclicConnes.connesι ℤ A 0 2 2 rfl).hom x) = rawReader2 x := by
  have h : CyclicConnes.connesι ℤ A 0 2 2 rfl ≫ reader2 = ModuleCat.ofHom rawReader2 := by
    dsimp only [CyclicConnes.connesι, MixedComplex.connesSummandι, reader2]
    rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
    simp only [dif_pos rfl, Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact ConcreteCategory.congr_hom h x

private theorem reader0_first_column (x : NonUnital.chainLevel ℤ A A 0) :
    reader0.hom ((CyclicConnes.connesι ℤ A 0 0 0 rfl).hom x) = rawReader0 x := by
  have h : CyclicConnes.connesι ℤ A 0 0 0 rfl ≫ reader0 = ModuleCat.ofHom rawReader0 := by
    dsimp only [CyclicConnes.connesι, MixedComplex.connesSummandι, reader0]
    rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact ConcreteCategory.congr_hom h x

private theorem N_zero_word (a : A) : (CyclicConnes.N ℤ A 0).hom (word0 a) = word0 a := by
  change TensorPower.consNorm ℤ A 0 (word0 a) = word0 a
  rw [TensorPower.consNorm_zero]
  rfl

private theorem s_word (n : ℕ) (a : A) (x : Fin n → A) :
    (CyclicConnes.s ℤ A n).hom (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ x) =
      1 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons a x) := by
  simp only [CyclicConnes.s, CyclicConnes.contraction, Homotopy.contractionComponent,
    NonUnital.bPrimeContractionOfLeftUnit_hom, NonUnital.extraDegeneracyWith_tprod]

private theorem a_two_word (a b c : A) :
    (CyclicConnes.a ℤ A 2).hom (word2 a b c) = word2 a b c - word2 c a b := by
  simp only [CyclicConnes.a, NonUnital.oneSubCyclicChainMap_f, ModuleCat.hom_sub,
    ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.id_apply]
  exact congrArg (fun x => word2 a b c - x)
    (NonUnital.consCyclic_triple_value ℤ A a b c)

private def positiveWord : R.X 2 := (CyclicConnes.connesι ℤ A 1 0 2 rfl).hom (word0 Polynomial.X)
private def correction : R.X 2 :=
  ((CyclicConnes.inclusion ℤ A ≫ CyclicConnes.projection ℤ A - 𝟙 R).f 2).hom positiveWord

private theorem correction_value :
    correction = (CyclicConnes.connesι ℤ A 0 2 2 rfl).hom
      (word2 1 1 Polynomial.X - word2 Polynomial.X 1 1) := by
  have h := ConcreteCategory.congr_hom (CyclicConnes.connesι_composite ℤ A 1 0 2 rfl)
    (word0 Polynomial.X)
  change ((CyclicConnes.inclusion ℤ A ≫ CyclicConnes.projection ℤ A).f 2).hom positiveWord =
    positiveWord + (CyclicConnes.squareCorrectionOriginal ℤ A 1 0 2 rfl).hom (word0 Polynomial.X) at h
  change ((CyclicConnes.inclusion ℤ A ≫ CyclicConnes.projection ℤ A).f 2).hom positiveWord - positiveWord = _
  rw [h, add_sub_cancel_left]
  change (CyclicConnes.connesι ℤ A 0 2 2 rfl).hom
    ((CyclicConnes.a ℤ A 2).hom ((CyclicConnes.s ℤ A 1).hom ((CyclicConnes.s ℤ A 0).hom
      ((CyclicConnes.N ℤ A 0).hom (word0 Polynomial.X))))) = _
  rw [N_zero_word, word0, s_word, s_word, a_two_word]
  rfl

private theorem correction_readout : reader2.hom correction = 1 := by
  rw [correction_value, reader2_first_column, map_sub, rawReader2_word, rawReader2_word]
  norm_num

example : reader2.hom correction = 1 := correction_readout

example : correction ≠ 0 := by
  intro h
  have e := correction_readout
  rw [h, map_zero] at e
  exact one_ne_zero e.symm

example : CyclicConnes.inclusion ℤ A ≫ CyclicConnes.projection ℤ A ≠ 𝟙 R := by
  intro h
  have e := correction_readout
  simp only [correction, h, sub_self, HomologicalComplex.zero_f,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e
  exact zero_ne_one e

example : HomologicalComplex.homologyMap (CyclicConnes.inclusion ℤ A ≫ CyclicConnes.projection ℤ A) 2 = 𝟙 _ := by
  simpa only [HomologicalComplex.homologyMap_id] using
    (CyclicConnes.comparisonHomotopyEquiv ℤ A).homotopyInvHomId.homologyMap_eq 2

example : CyclicConnes.cyclicι ℤ A 2 0 2 rfl ≫ C.d 2 1 = CyclicConnes.cyclicι ℤ A 1 0 1 rfl := by
  rw [CyclicConnes.cyclicι_d_zero_degree ℤ A 1 2 1 rfl rfl]
  simp only [if_neg (by decide : ¬ Even (1 : ℕ))]
  have hN : CyclicConnes.N ℤ A 0 = 𝟙 _ := by
    apply ModuleCat.hom_ext
    ext x
    change TensorPower.consNorm ℤ A 0 x = x
    rw [TensorPower.consNorm_zero]
    rfl
  rw [hN, Category.id_comp]

example : CyclicConnes.cyclicι ℤ A 1 0 1 rfl ≫ (CyclicConnes.projection ℤ A).f 1 =
    L.B 0 ≫ CyclicConnes.connesι ℤ A 0 1 1 rfl := by
  rw [CyclicConnes.cyclicι_projection, CyclicConnes.projectionCell_odd, CyclicConnes.B_eq]
  have hN : CyclicConnes.N ℤ A 0 = 𝟙 _ := by
    apply ModuleCat.hom_ext
    ext x
    change TensorPower.consNorm ℤ A 0 x = x
    rw [TensorPower.consNorm_zero]
    rfl
  rw [hN, Category.id_comp]

private def periodicUnit : R.X 2 := (CyclicConnes.connesι ℤ A 1 0 2 rfl).hom (word0 1)
private def periodicity2 : R.X 2 ⟶ R.X 0 :=
  L.connesPeriodicityF 2 ≫
    (R.extendXIso (ComplexShape.embeddingDown'Add (1 : ℕ) 2)
      (show (0 : ℕ) + 2 = 2 from rfl)).hom

private theorem periodicity_unit :
    periodicity2.hom periodicUnit = (CyclicConnes.connesι ℤ A 0 0 0 rfl).hom (word0 1) := by
  exact ConcreteCategory.congr_hom
    (L.connesSummandι_periodicityF 0 0 1 2 0 rfl rfl rfl) (word0 1)

private theorem unit_cycle : (R.d 2 1).hom periodicUnit = 0 := by
  have h := ConcreteCategory.congr_hom
    (CyclicConnes.connesι_d_zero_degree ℤ A 0 2 1 rfl rfl) (word0 1)
  change (R.d 2 1).hom periodicUnit =
    (CyclicConnes.connesι ℤ A 0 1 1 rfl).hom ((L.B 0).hom (word0 1)) at h
  have h2 : (1 : A) + 1 = 0 := by change Polynomial.C ((1 : F) + 1) = 0; norm_num
  have hb : (L.B 0).hom (word0 1) = 0 := by
    rw [word0, CyclicConnes.regularMixed, MixedComplex.ofBoundaryHomotopy_B,
      NonUnital.connesBoundaryHomotopy_hom, NonUnital.connesBoundary_zero_tprod]
    rw [← TensorProduct.add_tmul, h2, TensorProduct.zero_tmul]
  rw [h, hb, map_zero]

example : (R.d 2 1).hom periodicUnit = 0 := unit_cycle

example : reader0.hom (periodicity2.hom periodicUnit) = 1 := by
  rw [periodicity_unit, reader0_first_column, rawReader0, LinearMap.comp_apply,
    word0, zeroEquiv_tprod]
  rfl

private def positiveCoefficient (n : ℕ) (hn : n ≠ 0) : V →ₗ[ℤ] F :=
  (unitSubmodule ℤ A).liftQ (coeff n) (by
    change Submodule.span ℤ ({1} : Set A) ≤ _
    apply Submodule.span_le.mpr
    intro x hx
    have he : x = 1 := Set.mem_singleton_iff.mp hx
    rw [he]
    simp [coeff, LinearMap.mem_ker, hn])

private def normalizedTailReader : TensorPower ℤ 2 V →ₗ[ℤ] F :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) F).compLinearMap
    (Fin.cases (positiveCoefficient 1 (by decide))
      (fun _ : Fin 1 => positiveCoefficient 2 (by decide))))
private def normalizedReader : A ⊗[ℤ] TensorPower ℤ 2 V →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map (coeff 0) normalizedTailReader)
private def normalizedWord (a b : A) : A ⊗[ℤ] TensorPower ℤ 2 V :=
  (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
    (fun i : Fin 2 => (unitSubmodule ℤ A).mkQ (Fin.cons a (fun _ : Fin 1 => b) i))

private theorem normalizedReader_word (a b : A) :
    normalizedReader (normalizedWord a b) = a.coeff 1 * b.coeff 2 := by
  simp [normalizedReader, normalizedTailReader, normalizedWord, positiveCoefficient,
    coeff, Fin.prod_univ_two]

private theorem actual_signed_word :
    CyclicConnes.signedNormalizedPair ℤ A Polynomial.X (Polynomial.X ^ 2) =
      normalizedWord Polynomial.X (Polynomial.X ^ 2) -
        normalizedWord (Polynomial.X ^ 2) Polynomial.X := by
  rw [CyclicConnes.signedNormalizedPair, Symmetric.pairing_pair_as_tmul,
    TensorPower.signedShuffleProduct_one_one_tprod, one_smul,
    TensorProduct.tmul_sub, map_sub]
  simp only [Symmetric.normalizationProjection, normalizationProjection_f,
    normalizationLevelMap_tmul_tprod]
  rfl

private theorem signed_boundary_readout :
    normalizedReader (CyclicConnes.normalizedConnesWord ℤ A Polynomial.X (Polynomial.X ^ 2)) = 1 := by
  rw [CyclicConnes.normalizedConnesWord_eq_signedNormalizedPair, actual_signed_word,
    map_sub, normalizedReader_word, normalizedReader_word]
  norm_num

example : normalizedReader
    (CyclicConnes.normalizedConnesWord ℤ A Polynomial.X (Polynomial.X ^ 2)) = 1 :=
  signed_boundary_readout

example : CyclicConnes.normalizedConnesWord ℤ A Polynomial.X (Polynomial.X ^ 2) ≠ 0 := by
  intro h
  have e := signed_boundary_readout
  rw [h, map_zero] at e
  exact one_ne_zero e.symm

example : CyclicConnes.N ℤ A 1 ≫ CyclicConnes.cyclicι ℤ A 1 1 2 rfl ≫ (CyclicConnes.projection ℤ A).f 2 =
    L.B 1 ≫ CyclicConnes.connesι ℤ A 0 2 2 rfl := CyclicConnes.oddColumn_norm_B_one ℤ A

private def square : A →ₐ[ℤ] A := (Polynomial.aeval ((Polynomial.X : A) ^ 2)).restrictScalars ℤ
private def translate : A →ₐ[ℤ] A := (Polynomial.aeval ((Polynomial.X : A) + 1)).restrictScalars ℤ
private def coefficientMap : ModuleCat.of ℤ A ⟶ ModuleCat.of ℤ A :=
  ModuleCat.ofHom translate.toLinearMap

example : square ≠ AlgHom.id ℤ A := by
  intro h
  have he := congrArg (fun f : A →ₐ[ℤ] A => (f Polynomial.X).coeff 1) h
  norm_num [square] at he

example : coefficientMap ≠ 𝟙 (ModuleCat.of ℤ A) := by
  intro h
  have he := congrArg (fun f : ModuleCat.of ℤ A ⟶ ModuleCat.of ℤ A =>
    (f.hom Polynomial.X).coeff 0) h
  norm_num [coefficientMap, translate] at he

example : CyclicConnes.alternatingAlgebraMap ℤ square ≫ CyclicConnes.projection ℤ A =
    CyclicConnes.projection ℤ A ≫ CyclicConnes.regularTotalMap ℤ square :=
  CyclicConnes.projection_naturality ℤ square

example : IsIso (CyclicConnes.resolvedComparisonIso ℤ A (ModuleCat.of ℤ A) 1).hom := by
  infer_instance

example : CyclicCoefficients.baseChange ℤ square coefficientMap 1 ≫
      (CyclicConnes.resolvedComparisonIso ℤ A (ModuleCat.of ℤ A) 1).hom =
    (CyclicConnes.resolvedComparisonIso ℤ A (ModuleCat.of ℤ A) 1).hom ≫
      ResolvedCoefficientTensor.baseChange ℤ
        (CyclicConnes.liftedRegularTotalMap ℤ A square) coefficientMap 1 :=
  CyclicConnes.resolvedComparison_naturality ℤ A square coefficientMap 1

example : (CyclicConnes.ordinarySBIDiagram ℤ A (ModuleCat.of ℤ A)).Exact :=
  CyclicConnes.ordinarySBIDiagram_exact ℤ A (ModuleCat.of ℤ A)

end ModuleCat.Algebra.Hochschild.CyclicConnesCharacteristicTwoTests
