/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Canonical
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Integral canonical models and nonidentity coefficient maps

In the commutator Lie algebra of two-by-two integer matrices, the ordered
pair of off-diagonal matrix units has boundary minus the diagonal
commutator. Negative transpose induces a nonidentity canonical model map;
the two routes through its degree-two boundary square both have diagonal
coordinate one.

For the adjoint coefficient module, multiplication by two is a nonidentity
Lie-module map. Its degree-one tensor coordinate is two, and both routes
through the coefficient boundary square have diagonal coordinate minus two.
No scalar inversion or characteristic assumption enters these calculations.
-/

@[expose] public section

noncomputable section

open CategoryTheory ChevalleyEilenberg
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace CanonicalModelsAndMapsTests

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ

private def x : A := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def y : A := fun i j => if i = 1 ∧ j = 0 then 1 else 0
private def h : A := fun i j =>
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private lemma commutator : ⁅x, y⁆ = h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_two, x, y, h]

private def pair : Fin 2 → A := ![x, y]
private def word : ⋀[ℤ]^2 A := exteriorPower.ιMulti ℤ 2 pair
private def generator (a : A) : ⋀[ℤ]^1 A :=
  exteriorPower.ιMulti ℤ 1 (fun _ => a)

private abbrev decode := exteriorPower.oneEquiv ℤ A

private lemma bracket_word :
    decode (bracketBoundary ℤ A 1 pair) = -h := by
  have hi : Finset.Ici (0 : Fin 1) = {0} := by decide
  simp [bracketBoundary, pair, decode, Fin.sum_univ_one, hi, commutator]

private lemma differential_word :
    decode (differential ℤ A 1 word) = -h := by
  rw [word, differential_apply_ιMulti]
  exact bracket_word

private def negativeTranspose : A →ₗ⁅ℤ⁆ A where
  toLinearMap := -(Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℤ ℤ).toLinearMap
  map_lie' {a b} := by
    change -(a * b - b * a).transpose =
      (-a.transpose) * (-b.transpose) - (-b.transpose) * (-a.transpose)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg]
    abel

private lemma negativeTranspose_apply (a : A) :
    negativeTranspose a = -a.transpose := rfl

private lemma negativeTranspose_x : negativeTranspose x = -y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negativeTranspose_apply, x, y]

private lemma negativeTranspose_h : negativeTranspose h = -h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negativeTranspose_apply, h]

private lemma negativeTranspose_twice :
    negativeTranspose.comp negativeTranspose = LieHom.id := by
  apply LieHom.ext
  intro a
  change -(-a.transpose).transpose = a
  simp only [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

private lemma decode_map (a : ⋀[ℤ]^1 A) :
    decode (exteriorPower.map 1 negativeTranspose.toLinearMap a) =
      negativeTranspose (decode a) :=
  LinearMap.congr_fun (exteriorPower.oneEquiv_naturality negativeTranspose.toLinearMap) a

private abbrev model : Model ℤ := canonicalModel ℤ A
private abbrev complex := (Model.complexFunctor ℤ).obj model
private abbrev modelMap : complex ⟶ complex :=
  (Model.complexFunctor ℤ).map (canonicalMap ℤ A negativeTranspose)

private lemma complex_d :
    complex.d 2 1 = ModuleCat.ofHom (differential ℤ A 1) :=
  ChainData.complex_d_succ ℤ A (canonicalChainData ℤ A) 1

private lemma modelMap_component (n : ℕ) :
    modelMap.f n = chainObjectMap ℤ A negativeTranspose n :=
  Model.complexFunctor_map_f (canonicalMap ℤ A negativeTranspose) n

private lemma mapped_boundary :
    decode ((modelMap.f 1).hom ((complex.d 2 1).hom word)) = h := by
  rw [modelMap_component, complex_d]
  change decode (exteriorPower.map 1 negativeTranspose.toLinearMap
    (differential ℤ A 1 word)) = h
  rw [decode_map, differential_word, map_neg, negativeTranspose_h, neg_neg]

private lemma model_square :
    decode ((complex.d 2 1).hom ((modelMap.f 2).hom word)) =
      decode ((modelMap.f 1).hom ((complex.d 2 1).hom word)) := by
  have hs := congrArg (fun f : complex.X 2 ⟶ complex.X 1 => decode (f.hom word))
    (modelMap.comm 2 1)
  change decode ((complex.d 2 1).hom ((modelMap.f 2).hom word)) =
    decode ((modelMap.f 1).hom ((complex.d 2 1).hom word)) at hs
  exact hs

/-- The off-diagonal matrix units have the nonzero diagonal commutator. -/
example : ⁅x, y⁆ = h ∧ ⁅x, y⁆ 0 0 = 1 := by
  refine ⟨commutator, ?_⟩
  rw [commutator]
  simp [h]

/-- The actual tuple bracket boundary has diagonal coordinate minus one. -/
example : decode (bracketBoundary ℤ A 1 pair) 0 0 = -1 := by
  rw [bracket_word]
  simp [h]

/-- The canonical exterior differential has the same negative bracket value. -/
example : decode (differential ℤ A 1 word) 0 0 = -1 := by
  rw [differential_word]
  simp [h]

/-- This canonical differential is nonzero on the chosen degree-two wedge. -/
example : differential ℤ A 1 word ≠ 0 := by
  intro hz
  have hv := differential_word
  have hdecode : decode (0 : ⋀[ℤ]^1 A) = (0 : A) := by
    change exteriorPower.oneEquiv ℤ A (0 : ⋀[ℤ]^1 A) = (0 : A)
    exact (exteriorPower.oneEquiv ℤ A).map_zero
  have hzero : decode (differential ℤ A 1 word) = 0 :=
    (congrArg decode hz).trans hdecode
  have hc := congrArg (fun a : A => a 0 0) (hv.symm.trans hzero)
  norm_num [h] at hc

/-- The canonical chain-data boundary retains the computed negative commutator. -/
example : decode ((canonicalChainData ℤ A).d 1 word) = -h :=
  differential_word

/-- The bracket-presented canonical data retain their actual wedge formula. -/
example : (canonicalPresentedData ℤ A).d 1 word = bracketBoundary ℤ A 1 pair :=
  (canonicalPresentedData ℤ A).d_apply_ιMulti 1 pair

/-- Negative transpose moves the first off-diagonal unit to minus the second. -/
example : negativeTranspose x = -y ∧ negativeTranspose x ≠ x := by
  refine ⟨negativeTranspose_x, ?_⟩
  intro hx
  have hc := congrArg (fun a : A => a 1 0) hx
  rw [negativeTranspose_x] at hc
  norm_num [x, y] at hc

/-- The canonical model morphism is involutive under the actual model composition. -/
example : canonicalMap ℤ A negativeTranspose ≫ canonicalMap ℤ A negativeTranspose =
    𝟙 model := by
  rw [canonicalMap_comp, negativeTranspose_twice, canonicalMap_id]

/-- The canonical model functor reads the nonidentity degree-one exterior component. -/
example : decode ((modelMap.f 1).hom (generator x)) 1 0 = -1 := by
  rw [modelMap_component]
  change decode (exteriorPower.map 1 negativeTranspose.toLinearMap (generator x)) 1 0 = -1
  rw [decode_map]
  simp [generator, decode, negativeTranspose_x, y]

/-- Both routes through the actual degree-two chain square have coordinate one. -/
example :
    decode ((complex.d 2 1).hom ((modelMap.f 2).hom word)) 0 0 = 1 ∧
    decode ((modelMap.f 1).hom ((complex.d 2 1).hom word)) 0 0 = 1 := by
  rw [model_square, mapped_boundary]
  simp [h]

/-- The canonical model isomorphism preserves the nonzero generator coordinate. -/
example :
    decode ((((Model.complexFunctor ℤ).map (modelIsoCanonical ℤ model).hom).f 1).hom
      (generator x)) 0 1 = 1 := by
  rw [Model.complexFunctor_map_f]
  change decode (exteriorPower.map 1 (LinearMap.id : A →ₗ[ℤ] A) (generator x)) 0 1 = 1
  rw [exteriorPower.map_id]
  simp [decode, generator, x]

private def coefficientTwice : A →ₗ⁅ℤ,A⁆ A :=
  (2 : ℤ) • (LieModuleHom.id : A →ₗ⁅ℤ,A⁆ A)

private lemma coefficientTwice_apply (a : A) : coefficientTwice a = (2 : ℤ) • a := by
  simp [coefficientTwice, smul_apply, LieModuleHom.id_apply]

private def coefficientWord : (⋀[ℤ]^1 A) ⊗[ℤ] A := generator x ⊗ₜ[ℤ] y
private abbrev coefficientC := coefficientComplex ℤ A A
private abbrev coefficientMap : coefficientC ⟶ coefficientC :=
  coefficientComplexMap ℤ A A coefficientTwice

private def entry (i j : Fin 2) : A →ₗ[ℤ] ℤ where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def decodeCoefficientZero : ((⋀[ℤ]^0 A) ⊗[ℤ] A) →ₗ[ℤ] A :=
  (TensorProduct.lid ℤ A).toLinearMap.comp
    (TensorProduct.map (exteriorPower.zeroEquiv ℤ A).toLinearMap LinearMap.id)

private lemma decodeCoefficientZero_tmul (a : ⋀[ℤ]^0 A) (m : A) :
    decodeCoefficientZero (a ⊗ₜ[ℤ] m) = (exteriorPower.zeroEquiv ℤ A a) • m := by
  change (TensorProduct.lid ℤ A)
      (TensorProduct.map (exteriorPower.zeroEquiv ℤ A).toLinearMap LinearMap.id
        (a ⊗ₜ[ℤ] m)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  exact (TensorProduct.lid_tmul m (exteriorPower.zeroEquiv ℤ A a)).trans
    (Int.cast_smul_eq_zsmul ℤ (exteriorPower.zeroEquiv ℤ A a) m)

private def coefficientCoordinate : ((⋀[ℤ]^1 A) ⊗[ℤ] A) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map ((entry 0 1).comp decode.toLinearMap) (entry 1 0))

private lemma coefficientCoordinate_tmul (a : ⋀[ℤ]^1 A) (m : A) :
    coefficientCoordinate (a ⊗ₜ[ℤ] m) = decode a 0 1 * m 1 0 := by
  change (TensorProduct.lid ℤ ℤ)
      (TensorProduct.map ((entry 0 1).comp decode.toLinearMap) (entry 1 0)
        (a ⊗ₜ[ℤ] m)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

private lemma coefficient_boundary :
    (coefficientC.d 1 0).hom coefficientWord =
      -(exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ[ℤ] h) := by
  rw [coefficientComplex_d_succ]
  change coefficientDifferential ℤ A A 0
    (exteriorPower.ιMulti ℤ 1 (fun _ => x) ⊗ₜ[ℤ] y) = _
  rw [coefficientDifferential_ι_tmul, commutator]

private lemma coefficient_mapped_boundary :
    decodeCoefficientZero
      ((coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord)) =
        -(2 : ℤ) • h := by
  let z : coefficientC.X 0 := exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ[ℤ] h
  have hz : (coefficientC.d 1 0).hom coefficientWord = -z := coefficient_boundary
  have hm : (coefficientMap.f 0).hom z =
      exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ[ℤ] coefficientTwice h :=
    coefficientComplexMap_f_tmul ℤ A A coefficientTwice 0
      (exteriorPower.ιMulti ℤ 0 Fin.elim0) h
  have hd : decodeCoefficientZero ((coefficientMap.f 0).hom z) = (2 : ℤ) • h := by
    have hp := congrArg decodeCoefficientZero hm
    have he := decodeCoefficientZero_tmul (exteriorPower.ιMulti ℤ 0 Fin.elim0)
      (coefficientTwice h)
    have hval : (exteriorPower.zeroEquiv ℤ A
        (exteriorPower.ιMulti ℤ 0 Fin.elim0)) • coefficientTwice h = (2 : ℤ) • h := by
      rw [exteriorPower.zeroEquiv_ιMulti, one_smul, coefficientTwice_apply]
    exact hp.trans (he.trans hval)
  have hinput := congrArg
    (fun a : coefficientC.X 0 => decodeCoefficientZero ((coefficientMap.f 0).hom a)) hz
  have hnegative : decodeCoefficientZero ((coefficientMap.f 0).hom (-z)) =
      -((2 : ℤ) • h) :=
    (congrArg decodeCoefficientZero ((coefficientMap.f 0).hom.map_neg z)).trans
      ((map_neg decodeCoefficientZero _).trans (congrArg Neg.neg hd))
  exact (hinput.trans hnegative).trans (neg_smul (2 : ℤ) h).symm

private lemma coefficient_square :
    decodeCoefficientZero
        ((coefficientC.d 1 0).hom ((coefficientMap.f 1).hom coefficientWord)) =
      decodeCoefficientZero
        ((coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord)) := by
  have hs := congrArg
    (fun f : coefficientC.X 1 ⟶ coefficientC.X 0 =>
      decodeCoefficientZero (f.hom coefficientWord))
    (coefficientMap.comm 1 0)
  change decodeCoefficientZero
      ((coefficientC.d 1 0).hom ((coefficientMap.f 1).hom coefficientWord)) =
    decodeCoefficientZero
      ((coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord)) at hs
  exact hs

/-- Scalar multiplication by two is a nonidentity adjoint Lie-module morphism. -/
example : coefficientTwice x ≠ x := by
  intro hx
  have hc := congrArg (fun a : A => a 0 1) hx
  rw [coefficientTwice_apply] at hc
  norm_num [x] at hc

/-- The exterior-first coefficient word has nonzero coordinate one. -/
example : coefficientCoordinate coefficientWord = 1 := by
  rw [coefficientWord, coefficientCoordinate_tmul]
  simp [decode, generator, x, y]

/-- The canonical coefficient map doubles its actual degree-one tensor coordinate. -/
example : coefficientCoordinate ((coefficientMap.f 1).hom coefficientWord) = 2 := by
  rw [coefficientWord, coefficientComplexMap_f_tmul, coefficientCoordinate_tmul,
    coefficientTwice_apply]
  simp [decode, generator, x, y]

/-- The adjoint coefficient boundary has diagonal coordinate minus one. -/
example : decodeCoefficientZero ((coefficientC.d 1 0).hom coefficientWord) 0 0 = -1 := by
  rw [coefficient_boundary, map_neg, decodeCoefficientZero_tmul,
    exteriorPower.zeroEquiv_ιMulti, one_smul]
  simp [h]

/-- Actual coefficient-map naturality has the same nonzero minus-two value on both routes. -/
example :
    decodeCoefficientZero
      ((coefficientC.d 1 0).hom ((coefficientMap.f 1).hom coefficientWord)) 0 0 = -2 ∧
    decodeCoefficientZero
      ((coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord)) 0 0 = -2 := by
  rw [coefficient_square, coefficient_mapped_boundary]
  simp [h]

/-- The mapped coefficient boundary is nonzero as an actual degree-zero tensor. -/
example : (coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord) ≠ 0 := by
  intro hz
  have hv := coefficient_mapped_boundary
  have hdecode : decodeCoefficientZero (0 : (⋀[ℤ]^0 A) ⊗[ℤ] A) = (0 : A) := by
    have hs := LinearMapClass.map_smul (R := ℤ)
      (M := (⋀[ℤ]^0 A) ⊗[ℤ] A) (M₂ := A)
      (F := ((⋀[ℤ]^0 A) ⊗[ℤ] A) →ₗ[ℤ] A)
      decodeCoefficientZero (0 : ℤ) (0 : (⋀[ℤ]^0 A) ⊗[ℤ] A)
    simpa only [zero_smul] using hs
  have hzero : decodeCoefficientZero
      ((coefficientMap.f 0).hom ((coefficientC.d 1 0).hom coefficientWord)) = 0 :=
    (congrArg decodeCoefficientZero hz).trans hdecode
  have hc := congrArg (fun a : A => a 0 0) (hv.symm.trans hzero)
  norm_num [h] at hc

universe u v w w'

/-- Differential naturality also retains independent source and target coefficient universes. -/
example {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
    {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (n : ℕ) :
    (f.toLinearMap.lTensor (⋀[R]^n L)).comp (coefficientDifferential R L M n) =
      (coefficientDifferential R L N n).comp (f.toLinearMap.lTensor (⋀[R]^(n + 1) L)) :=
  coefficientDifferential_naturality R L M f n

end CanonicalModelsAndMapsTests
