/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.CoefficientDecomposableShuffleRelations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Decomposable shuffle classes with polynomial evaluation coefficients

The algebra is ℚ[X] and the coefficient module is ℚ, with X acting by evaluation
at 1. The genuine (1,1)-shuffle of X and X² has a nonzero raw tensor coordinate,
belongs to the decomposable relation submodule, and maps to zero under the actual
canonical quotient comparison. In degree one the class of 1 ⊗ X has coordinate 1
and retains a nonzero class through that same canonical comparison.
-/

noncomputable section

open CategoryTheory ModuleCat.Algebra.Hochschild.Symmetric
open AlgebraicTopology.EilenbergZilber
open scoped TensorProduct BigOperators

namespace MathlibExtTest.Algebra.Homology.Hochschild.CoefficientDecomposablePolynomial

private abbrev A := Polynomial ℚ
private abbrev ε : A →ₐ[ℚ] ℚ := Polynomial.aeval (1 : ℚ)
private instance coefficientAction : Module A ℚ := Module.compHom ℚ ε.toRingHom
private instance coefficientComm : SMulCommClass ℚ A ℚ where
  smul_comm r a m := mul_left_comm r (ε a) m
private instance coefficientTower : IsScalarTower ℚ A ℚ where
  smul_assoc r a m := by
    change ε (r • a) * m = r * (ε a * m)
    rw [map_smul]
    exact mul_assoc r (ε a) m

private abbrev word₂ (a b : A) : ℚ ⊗[ℚ] TensorPower ℚ 2 A :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 2 => if i = 0 then a else b)
private abbrev input (a b : A) :
    (ULift.{0} A ⊗[ℚ] TensorPower ℚ 1 A) ⊗[ℚ] (ℚ ⊗[ℚ] TensorPower ℚ 1 A) :=
  ((ULift.up (1 : A) : ULift.{0} A) ⊗ₜ[ℚ]
      PiTensorProduct.tprod ℚ (fun _ : Fin 1 => a)) ⊗ₜ[ℚ]
    ((1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => b))
private abbrev generator : ℚ ⊗[ℚ] TensorPower ℚ 2 A :=
  coefficientShufflePairingMap ℚ A ℚ 1 1 (input Polynomial.X (Polynomial.X ^ 2))
private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma identity_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
  intro h
  have hv := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
  have : (0 : Fin 2) = 1 := by simpa [τ] using hv
  exact (by decide : (0 : Fin 2) ≠ 1) this
private lemma permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, identity_ne_swap]
private def oneOneShuffleEquiv : Shuffle 1 1 ≃ Equiv.Perm (Fin 2) where
  toFun s := s.perm
  invFun e := ⟨e, by
    constructor <;> intro i j hij <;> exact (hij.ne (Subsingleton.elim i j)).elim⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl
private lemma signed_one_one :
    Equiv.Perm.signedShuffleElement 1 1 =
      MonoidAlgebra.single 1 (1 : ℚ) - MonoidAlgebra.single τ 1 := by
  classical
  have hsum :
      (∑ s : Shuffle 1 1, MonoidAlgebra.single s.perm ((s.perm.sign : ℤ) : ℚ)) =
        ∑ e : Equiv.Perm (Fin 2), MonoidAlgebra.single e ((e.sign : ℤ) : ℚ) :=
    Fintype.sum_equiv oneOneShuffleEquiv _ _ (fun _ => rfl)
  have hs : τ.sign = (-1 : ℤˣ) := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have hsQ : ((τ.sign : ℤ) : ℚ) = -1 := by rw [hs]; rfl
  rw [Equiv.Perm.signedShuffleElement, hsum, permutations_two,
    Finset.sum_pair identity_ne_swap]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, hsQ,
    MonoidAlgebra.single_neg, sub_eq_add_neg]
private lemma rational_single (e : Equiv.Perm (Fin 2)) (c : ℚ) :
    TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := A) 2
        (MonoidAlgebra.single e c) =
      c • TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := ℚ) (V := A) 2 e := by
  simpa [TensorPower.coefficientRationalPermutationAction] using
    TensorPower.coefficientPermutationGroupAlgebraAction_single
      (k := ℚ) (M := ℚ) (V := A) 2 e c
private lemma swap_word (a b : A) :
    TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := ℚ) (V := A) 2 τ
      (word₂ a b) = word₂ b a := by
  rw [word₂, TensorPower.coefficientPermutationRepresentation_tprod, word₂]
  apply congrArg (fun f : Fin 2 → A => (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ f)
  funext i
  fin_cases i <;> simp [τ, Equiv.swap_apply_def]
private lemma generator_as_words :
    generator = word₂ Polynomial.X (Polynomial.X ^ 2) -
      word₂ (Polynomial.X ^ 2) Polynomial.X := by
  have happend : Fin.append (fun _ : Fin 1 => (Polynomial.X : A))
      (fun _ : Fin 1 => (Polynomial.X : A) ^ 2) =
        (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.X ^ 2) := by
    funext i
    fin_cases i <;> rfl
  have hmul :
      (TensorPower.mulEquiv (R := ℚ) (M := A) (n := 1) (m := 1)).toLinearMap
        (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A)) ⊗ₜ[ℚ]
          PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A) ^ 2)) =
        PiTensorProduct.tprod ℚ (fun i : Fin 2 =>
          if i = 0 then Polynomial.X else Polynomial.X ^ 2) := by
    have h := (TensorPower.gMul_def (R := ℚ) (M := A)
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A)))
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A) ^ 2))).symm.trans
        (TensorPower.tprod_mul_tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A))
          (fun _ : Fin 1 => (Polynomial.X : A) ^ 2))
    rw [happend] at h
    convert h using 1 <;> rfl
  have hraw : generator = (1 : ℚ) ⊗ₜ[ℚ]
      TensorPower.signedShuffleEnd (k := ℚ) (V := A) 1 1
        (PiTensorProduct.tprod ℚ (fun i : Fin 2 =>
          if i = 0 then Polynomial.X else Polynomial.X ^ 2)) := by
    dsimp only [generator, input]
    rw [coefficientShufflePairingMap_tmul]
    rw [one_smul, TensorPower.signedShuffleProduct, LinearMap.comp_apply, hmul]
  have haction : TensorPower.coefficientRationalPermutationAction
      (k := ℚ) (M := ℚ) (V := A) 2 (Equiv.Perm.signedShuffleElement 1 1)
        (word₂ Polynomial.X (Polynomial.X ^ 2)) =
      (1 : ℚ) ⊗ₜ[ℚ] TensorPower.signedShuffleEnd (k := ℚ) (V := A) 1 1
        (PiTensorProduct.tprod ℚ (fun i : Fin 2 =>
          if i = 0 then Polynomial.X else Polynomial.X ^ 2)) := by
    rw [TensorPower.coefficientRationalPermutationAction_eq_map,
      TensorPower.rationalPermutationAction_signedShuffle (k := ℚ) (V := A) 1 1]
    simp only [word₂, TensorProduct.map_tmul, LinearMap.id_apply]
  calc
    generator = TensorPower.coefficientRationalPermutationAction
        (k := ℚ) (M := ℚ) (V := A) 2 (Equiv.Perm.signedShuffleElement 1 1)
          (word₂ Polynomial.X (Polynomial.X ^ 2)) := hraw.trans haction.symm
    _ = _ := by
      rw [signed_one_one, map_sub, rational_single, rational_single, map_one]
      simp only [one_smul, LinearMap.sub_apply, one_apply_eq_self, swap_word]

private def tailCoordinate : TensorPower ℚ 2 A →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      (fun i : Fin 2 => Polynomial.lcoeff ℚ (if i = 0 then 1 else 2)))
private def tensorCoordinate : ℚ ⊗[ℚ] TensorPower ℚ 2 A →ₗ[ℚ] ℚ :=
  tailCoordinate.comp (TensorProduct.lid ℚ (TensorPower ℚ 2 A)).toLinearMap
private lemma generator_coordinate : tensorCoordinate generator = 1 := by
  rw [generator_as_words]
  simp [tensorCoordinate, tailCoordinate, word₂, Polynomial.lcoeff_apply,
    MultilinearMap.compLinearMap_apply, Fin.prod_univ_two]
private lemma generator_nonzero : generator ≠ 0 := by
  intro h
  have hv := congrArg tensorCoordinate h
  rw [generator_coordinate, map_zero] at hv
  norm_num at hv
private lemma generator_mem : generator ∈ coefficientDecomposableShuffleRelations ℚ A ℚ 2 :=
  coefficientPair_mem_decomposable ℚ A ℚ 1 1 (by decide) (by decide)
    (ULift.up (1 : A)) 1
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => Polynomial.X))
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => Polynomial.X ^ 2))
private lemma generator_quotient_image_zero :
    (coefficientDecomposableShuffleQuotientIso ℚ A ℚ 2).hom.hom
      ((coefficientDecomposableShuffleRelations ℚ A ℚ 2).mkQ generator) = 0 := by
  rw [coefficientDecomposableShuffleQuotientIso_mk]
  have hraw : generator ∈ rawPositiveRelations ℚ A ℚ 2 := by
    rw [← coefficientDecomposableShuffleRelations_eq]
    exact generator_mem
  have hk : generator ∈ LinearMap.ker (rawPositiveRelations ℚ A ℚ 2).mkQ := by
    simpa only [Submodule.ker_mkQ] using hraw
  exact hk

private abbrev oneWord : ℚ ⊗[ℚ] TensorPower ℚ 1 A :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => Polynomial.X)
private def oneCoordinate : ℚ ⊗[ℚ] TensorPower ℚ 1 A →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ 1).comp
    ((PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0).toLinearMap.comp
      (TensorProduct.lid ℚ (TensorPower ℚ 1 A)).toLinearMap)
private lemma one_coordinate : oneCoordinate oneWord = 1 := by
  simp [oneCoordinate, oneWord, Polynomial.lcoeff_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
private lemma relations_one : rawPositiveRelations ℚ A ℚ 1 = ⊥ := by
  letI : MonoidalCategoryStruct (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℚ)
  letI : MonoidalCategory (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℚ)
  letI : MonoidalPreadditive (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℚ)
  letI : MonoidalLinear ℚ (ModuleCat.{0} ℚ) :=
    ModuleCat.UniverseTensor.monoidalLinear.{0, 0} (R := ℚ)
  exact HomologicalComplex.ChainGradedPairing.positiveImages_one (pairing ℚ A ℚ)
private lemma one_raw_class_nonzero : (rawPositiveRelations ℚ A ℚ 1).mkQ oneWord ≠ 0 := by
  intro h
  have hm : oneWord ∈ LinearMap.ker (rawPositiveRelations ℚ A ℚ 1).mkQ := h
  rw [Submodule.ker_mkQ, relations_one] at hm
  have hz : oneWord = 0 := by simpa only [Submodule.mem_bot] using hm
  have hv := congrArg oneCoordinate hz
  rw [one_coordinate, map_zero] at hv
  norm_num at hv
private lemma one_quotient_image_nonzero :
    (coefficientDecomposableShuffleQuotientIso ℚ A ℚ 1).hom.hom
      ((coefficientDecomposableShuffleRelations ℚ A ℚ 1).mkQ oneWord) ≠ 0 := by
  rw [coefficientDecomposableShuffleQuotientIso_mk]
  exact one_raw_class_nonzero
private lemma one_class_nonzero :
    (coefficientDecomposableShuffleRelations ℚ A ℚ 1).mkQ oneWord ≠ 0 := by
  intro h
  apply one_quotient_image_nonzero
  rw [h, map_zero]
private lemma one_not_relation : oneWord ∉ coefficientDecomposableShuffleRelations ℚ A ℚ 1 := by
  intro h
  have hk : oneWord ∈ LinearMap.ker (coefficientDecomposableShuffleRelations ℚ A ℚ 1).mkQ := by
    simpa only [Submodule.ker_mkQ] using h
  exact one_class_nonzero hk

example : regularCoefficientEvaluation ℚ A ℚ 2 1
    ((ULift.up (Polynomial.X : A) : ULift.{0} A) ⊗ₜ[ℚ]
      PiTensorProduct.tprod ℚ (fun _ : Fin 1 => Polynomial.X)) =
    (2 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => Polynomial.X) := by
  rw [regularCoefficientEvaluation_tmul]
  change (ε Polynomial.X * 2) ⊗ₜ[ℚ] _ = (2 : ℚ) ⊗ₜ[ℚ] _
  rw [Polynomial.aeval_X]
  simp only [one_mul]

example : generator ≠ 0 ∧ generator ∈ coefficientDecomposableShuffleRelations ℚ A ℚ 2 ∧
    (coefficientDecomposableShuffleQuotientIso ℚ A ℚ 2).hom.hom
      ((coefficientDecomposableShuffleRelations ℚ A ℚ 2).mkQ generator) = 0 :=
  ⟨generator_nonzero, generator_mem, generator_quotient_image_zero⟩

example : oneWord ∉ coefficientDecomposableShuffleRelations ℚ A ℚ 1 ∧
    (coefficientDecomposableShuffleRelations ℚ A ℚ 1).mkQ oneWord ≠ 0 ∧
    (coefficientDecomposableShuffleQuotientIso ℚ A ℚ 1).hom.hom
      ((coefficientDecomposableShuffleRelations ℚ A ℚ 1).mkQ oneWord) ≠ 0 :=
  ⟨one_not_relation, one_class_nonzero, one_quotient_image_nonzero⟩

end MathlibExtTest.Algebra.Homology.Hochschild.CoefficientDecomposablePolynomial
