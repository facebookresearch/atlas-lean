/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.ResolvedNormalizedShuffle
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Signed normalized shuffle readouts over a nonflat polynomial algebra

The algebra `(ℤ/2)[T]` is nonflat over `ℤ`. Its normalized `(1,1)` shuffle on
`T,T²` has a nonzero coefficient readout. Algebra squaring sends it to the
actual `T²,T⁴` shuffle with the corresponding nonzero readout. The integer
permutation signs remain in the word formula before reduction modulo two.

The normalized regular Connes boundary on `T ⊗ T²` gives the same concrete
signed word. The resolved shuffle naturality and normalization comparison are
used without a flat-term or ordinary cyclic homology identification.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped TensorProduct MonoidalCategory BigOperators

namespace ModuleCat.Algebra.Hochschild.CharacteristicTwoShuffleTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev V := ModuleCat.Algebra.Hochschild.quotientCarrier ℤ A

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

private def square : A →ₐ[ℤ] A :=
  (Polynomial.aeval ((Polynomial.X : A) ^ 2)).restrictScalars ℤ
private def translate : A →ₐ[ℤ] A :=
  (Polynomial.aeval ((Polynomial.X : A) + 1)).restrictScalars ℤ
private def coefficientMap : ModuleCat.of ℤ A ⟶ ModuleCat.of ℤ A :=
  ModuleCat.ofHom translate.toLinearMap

example : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun a : A => (2 : ℤ) • a) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : A) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  have he : (2 : ℤ) • (1 : A) = (2 : ℤ) • (0 : A) := by
    norm_num [zsmul_eq_mul, h2]
  exact one_ne_zero (hi he)

example : square ≠ AlgHom.id ℤ A := by
  intro h
  have hx := congrArg (fun g : A →ₐ[ℤ] A => (g Polynomial.X).coeff 1) h
  norm_num [square] at hx

private def forwardShuffle : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 where
  perm := Equiv.refl _
  isShuffle := by
    constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h

private def reverseShuffle : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 where
  perm := Equiv.swap 0 1
  isShuffle := by
    constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp at h

private theorem shuffle_cases (s : AlgebraicTopology.EilenbergZilber.Shuffle 1 1) :
    s = forwardShuffle ∨ s = reverseShuffle := by
  have hinj := s.perm.injective
  by_cases h0 : s.perm 0 = 0
  · left
    apply AlgebraicTopology.EilenbergZilber.Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · have h1 : s.perm 1 ≠ 0 := by
        intro h
        have he : (1 : Fin 2) = 0 := hinj (h.trans h0.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) he
      have hval : (s.perm 1).val = 1 := by
        have hb := (s.perm 1).isLt
        have hn : (s.perm 1).val ≠ 0 := by intro h; exact h1 (Fin.ext h)
        omega
      exact Fin.ext hval
  · right
    have h01 : s.perm 0 = 1 := by
      apply Fin.ext
      have hb := (s.perm 0).isLt
      have hn : (s.perm 0).val ≠ 0 := by intro h; exact h0 (Fin.ext h)
      omega
    have h10 : s.perm 1 = 0 := by
      have hn : s.perm 1 ≠ 1 := by
        intro h
        have he : (1 : Fin 2) = 0 := hinj (h.trans h01.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) he
      apply Fin.ext
      have hb := (s.perm 1).isLt
      have hnv : (s.perm 1).val ≠ 1 := by intro h; exact hn (Fin.ext h)
      omega
    apply AlgebraicTopology.EilenbergZilber.Shuffle.ext
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa [reverseShuffle] using h01
    · simpa [reverseShuffle] using h10

private theorem signed_shuffle_one_one (a b : A) :
    TensorPower.signedShuffleProduct (k := ℤ) (V := A) 1 1
      (PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a) ⊗ₜ[ℤ]
        PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)) =
      PiTensorProduct.tprod ℤ (Fin.cons a (fun _ : Fin 1 => b)) -
        PiTensorProduct.tprod ℤ (Fin.cons b (fun _ : Fin 1 => a)) := by
  classical
  have hu : (Finset.univ : Finset (AlgebraicTopology.EilenbergZilber.Shuffle 1 1)) =
      {forwardShuffle, reverseShuffle} := by
    ext s
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    exact shuffle_cases s
  have hne : forwardShuffle ≠ reverseShuffle := by
    intro h
    have e := congrArg (fun s : AlgebraicTopology.EilenbergZilber.Shuffle 1 1 => s.perm 0) h
    norm_num [forwardShuffle, reverseShuffle] at e
  rw [TensorPower.signedShuffleProduct_tprod, hu]
  simp only [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  have hf : (fun i : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      (forwardShuffle.perm.symm i)) = Fin.cons a (fun _ : Fin 1 => b) := by
    funext i
    fin_cases i <;> rfl
  have hr : (fun i : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      (reverseShuffle.perm.symm i)) = Fin.cons b (fun _ : Fin 1 => a) := by
    funext i
    fin_cases i <;> rfl
  rw [hf, hr]
  norm_num [AlgebraicTopology.EilenbergZilber.shuffleSignZ,
    forwardShuffle, reverseShuffle, sub_eq_add_neg]

private def positiveCoefficient (n : ℕ) (hn : n ≠ 0) : V →ₗ[ℤ] F :=
  (ModuleCat.Algebra.Hochschild.unitSubmodule ℤ A).liftQ
    ((Polynomial.lcoeff F n).restrictScalars ℤ) (by
      change Submodule.span ℤ ({1} : Set A) ≤ _
      apply Submodule.span_le.mpr
      intro x hx
      have he : x = 1 := Set.mem_singleton_iff.mp hx
      rw [he]
      simp [LinearMap.mem_ker, hn])

private def tailReader (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    TensorPower ℤ 2 V →ₗ[ℤ] F :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Fin 2) F).compLinearMap
    (Fin.cases (positiveCoefficient p hp) (fun _ : Fin 1 => positiveCoefficient q hq)))

private def reader (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    A ⊗[ℤ] TensorPower ℤ 2 V →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map
    ((Polynomial.lcoeff F 0).restrictScalars ℤ) (tailReader p q hp hq))

private def normalizedWord (a b : A) : A ⊗[ℤ] TensorPower ℤ 2 V :=
  (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ
    (fun i : Fin 2 => (unitSubmodule ℤ A).mkQ
      (Fin.cons a (fun _ : Fin 1 => b) i))

private theorem reader_normalizedWord (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (a b : A) : reader p q hp hq (normalizedWord a b) = a.coeff p * b.coeff q := by
  simp [reader, normalizedWord, tailReader, positiveCoefficient, Fin.prod_univ_two]

private def inputWord (a b : A) : (GroundCyclic.rawShuffleInput ℤ A).X 2 :=
  (HomologicalComplex.ιTensorObj
    (Symmetric.chainComplex ℤ A (ULift.{0} A)) (Symmetric.chainComplex ℤ A A)
    1 1 2 rfl).hom
      ((ULift.up (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) ⊗ₜ[ℤ]
        ((1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)))

private def signedNormalizedWord (a b : A) : (Symmetric.normalizedChainComplex ℤ A A).X 2 :=
  ((GroundCyclic.rawNormalizedShuffle ℤ A).f 2).hom (inputWord a b)

private theorem signedNormalizedWord_eq (a b : A) :
    signedNormalizedWord a b = normalizedWord a b - normalizedWord b a := by
  change ((Symmetric.normalizationProjection ℤ A A).f 2).hom
    (((Symmetric.pairing ℤ A A).pair 1 1).hom
      ((ULift.up (1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => a)) ⊗ₜ[ℤ]
        ((1 : A) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)))) = _
  rw [Symmetric.pairing_pair_as_tmul, signed_shuffle_one_one, one_smul,
    TensorProduct.tmul_sub, map_sub]
  simp only [Symmetric.normalizationProjection, normalizationProjection_f,
    ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod]
  rfl

example : signedNormalizedWord Polynomial.X (Polynomial.X ^ 2) =
    normalizedWord Polynomial.X (Polynomial.X ^ 2) -
      normalizedWord (Polynomial.X ^ 2) Polynomial.X := signedNormalizedWord_eq _ _

private theorem signed_readout : reader 1 2 (by decide) (by decide)
    (signedNormalizedWord Polynomial.X (Polynomial.X ^ 2)) = 1 := by
  rw [signedNormalizedWord_eq, map_sub, reader_normalizedWord, reader_normalizedWord]
  norm_num

example : reader 1 2 (by decide) (by decide)
    (signedNormalizedWord Polynomial.X (Polynomial.X ^ 2)) = 1 := signed_readout

example : signedNormalizedWord Polynomial.X (Polynomial.X ^ 2) ≠ 0 := by
  intro h
  have e := signed_readout
  rw [h, map_zero] at e
  exact one_ne_zero e.symm

private theorem mapped_signed_word :
    ((GroundCyclic.regularNormalizedMap ℤ square).f 2).hom
      (signedNormalizedWord Polynomial.X (Polynomial.X ^ 2)) =
        signedNormalizedWord (Polynomial.X ^ 2) (Polynomial.X ^ 4) := by
  rw [signedNormalizedWord_eq, map_sub, signedNormalizedWord_eq]
  simp only [normalizedWord, GroundCyclic.regularNormalizedMap,
    Symmetric.normalizedCoefficientMap_f_tprod, map_one]
  congr 2 <;> funext i <;> fin_cases i <;> simp [square, map_pow, pow_mul]

example : reader 2 4 (by decide) (by decide)
    (((GroundCyclic.regularNormalizedMap ℤ square).f 2).hom
      (signedNormalizedWord Polynomial.X (Polynomial.X ^ 2))) = 1 := by
  rw [mapped_signed_word, signedNormalizedWord_eq, map_sub,
    reader_normalizedWord, reader_normalizedWord]
  norm_num

private def normalizedConnesWord (a b : A) : (Symmetric.normalizedChainComplex ℤ A A).X 2 :=
  ((Symmetric.normalizationProjection ℤ A A).f 2).hom
    (((GroundCyclic.regularMixed ℤ A).B 1).hom
      (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)))

private theorem unitClass_zero : (unitSubmodule ℤ A).mkQ (1 : A) = 0 :=
  (Submodule.Quotient.eq_zero_iff_mem).mpr (one_mem_unitSubmodule ℤ A)

private theorem normalized_unit_tail (a b : A) :
    ((Symmetric.normalizationProjection ℤ A A).f 2).hom
      (a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (Fin.cons 1 (fun _ : Fin 1 => b))) = 0 := by
  rw [Symmetric.normalizationProjection, normalizationProjection_f,
    normalizationLevelMap_tmul_tprod]
  have hz : PiTensorProduct.tprod ℤ
      (fun i : Fin 2 => (unitSubmodule ℤ A).mkQ
        (Fin.cons (1 : A) (fun _ : Fin 1 => b) i)) = 0 :=
    (PiTensorProduct.tprod ℤ).map_coord_zero 0 unitClass_zero
  rw [hz, TensorProduct.tmul_zero]

example : normalizedConnesWord Polynomial.X (Polynomial.X ^ 2) =
    signedNormalizedWord Polynomial.X (Polynomial.X ^ 2) := by
  rw [normalizedConnesWord, GroundCyclic.regularMixed_B,
    NonUnital.connesBoundary_one_tprod, signedNormalizedWord_eq]
  simp only [map_add, map_sub, normalized_unit_tail, add_zero, sub_zero]
  simp only [Symmetric.normalizationProjection, normalizationProjection_f,
    normalizationLevelMap_tmul_tprod]
  rfl

example : GroundCyclic.normalizedShuffleAlgebraMap ℤ square ≫
    GroundCyclic.normalizedShuffle ℤ A = GroundCyclic.normalizedShuffle ℤ A ≫
      GroundCyclic.regularNormalizedMap ℤ square :=
  GroundCyclic.normalizedShuffle_naturality ℤ square

example : ResolvedCoefficientTensor.baseChange ℤ
      (GroundCyclic.normalizedShuffleAlgebraMap ℤ square) coefficientMap 2 ≫
        GroundCyclic.resolvedNormalizedShuffle ℤ (A := A) (ModuleCat.of ℤ A) 2 =
    GroundCyclic.resolvedNormalizedShuffle ℤ (A := A) (ModuleCat.of ℤ A) 2 ≫
      GroundCyclic.normalizedBaseChange ℤ square coefficientMap 2 :=
  GroundCyclic.resolvedNormalizedShuffle_naturality ℤ square coefficientMap 2

example : IsIso ((ResolvedCoefficientTensor.complexMap ℤ
    (GroundCyclic.regularNormalizationEquiv ℤ A).hom 1).app (ModuleCat.of ℤ A)) := by
  change IsIso (GroundCyclic.normalizedHomologyIso ℤ (A := A) (ModuleCat.of ℤ A) 1).hom
  infer_instance

end ModuleCat.Algebra.Hochschild.CharacteristicTwoShuffleTests
