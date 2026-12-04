/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.Hochschild.RationalEulerianComplex
import MathlibExt.Algebra.Homology.Hochschild.EulerianShuffleWeights
import Mathlib.Tactic.Convert
import MathlibExt.LinearAlgebra.TensorPower.EulerianAntisymmetrization
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Data.Fintype.Perm
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Module
meta import Mathlib.Tactic.NormNum

/-!
# Eulerian operations with a projective nonfree coefficient

For A = ℚ×ℚ, the first-factor coefficient M = ℚ is an explicit direct summand of A.
It is not free: the nonzero idempotent (0,1) annihilates it. On 1⊗eL⊗eR the two
degree-two Eulerian projectors have ordered/reversed coordinates (1/2,1/2) and
(1/2,−1/2). The rational convolution at two has coordinates (3,−1).
The full boundary is 1⊗eR, and both routes through its convolution square have value 2.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct BigOperators

namespace EulerianProjectiveCoefficientTests

private abbrev A := ℚ × ℚ
local instance : Module A ℚ := Module.compHom ℚ (RingHom.fst ℚ ℚ)
local instance : IsScalarTower ℚ A ℚ where
  smul_assoc r a m := mul_assoc r a.1 m
local instance : SMulCommClass ℚ A ℚ where
  smul_comm r a m := mul_left_comm r a.1 m

private def inclusion : ℚ →ₗ[A] A where
  toFun m := (m, 0)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp
  map_smul' a m := Prod.ext rfl (mul_zero a.2).symm
private def projection : A →ₗ[A] ℚ where
  toFun a := a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma split : projection.comp inclusion = LinearMap.id := by
  apply LinearMap.ext
  intro m
  change (m, (0 : ℚ)).1 = m
  rfl
private lemma coefficient_projective : Module.Projective A ℚ :=
  Module.Projective.of_split inclusion projection split
private lemma coefficient_not_free : ¬ Module.Free A ℚ := by
  intro h
  let : Module.Free A ℚ := h
  have he : ((0, 1) : A) = 0 := eq_of_smul_eq_smul (fun m : ℚ => rfl)
  have hs := congrArg Prod.snd he
  norm_num at hs

private abbrev C₂ := ℚ ⊗[ℚ] TensorPower ℚ 2 A
private abbrev C₁ := ℚ ⊗[ℚ] TensorPower ℚ 1 A
private abbrev eL : A := (1, 0)
private abbrev eR : A := (0, 1)
private abbrev word (m : ℚ) (a b : A) : C₂ :=
  m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (Fin.cons a (fun _ : Fin 1 => b))
private abbrev word₁ (m : ℚ) (a : A) : C₁ :=
  m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => a)
private abbrev w := word 1 eL eR
private abbrev v := word 1 eR eL
private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private abbrev S : Module.End ℚ C₂ :=
  TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := ℚ) (V := A) 2 τ
private abbrev P (i : ℕ) := coefficientEulerianOperator ℚ A ℚ 2 i
private abbrev Λ (n : ℕ) := rationalConvolutionOperator ℚ A ℚ n 2
private abbrev d : C₂ →ₗ[ℚ] C₁ := ((chainComplex ℚ A ℚ).d 2 1).hom

private def entry (i : Fin 2) : A →ₗ[ℚ] ℚ :=
  if i = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ
private def evaluate (i j : Fin 2) : C₂ →ₗ[ℚ] ℚ :=
  (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    (fun t : Fin 2 => if t = 0 then entry i else entry j))).comp
      (TensorProduct.lid ℚ (TensorPower ℚ 2 A)).toLinearMap
private lemma evaluate_word (i j : Fin 2) (m : ℚ) (a b : A) :
    evaluate i j (word m a b) = m * (entry i a * entry j b) := by
  simp only [evaluate, word, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one,
    if_true, if_neg (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
private def boundaryCoordinate : C₁ →ₗ[ℚ] ℚ :=
  (LinearMap.snd ℚ ℚ ℚ).comp
    ((PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0).toLinearMap.comp
      (TensorProduct.lid ℚ (TensorPower ℚ 1 A)).toLinearMap)
private lemma boundaryCoordinate_word (m : ℚ) (a : A) :
    boundaryCoordinate (word₁ m a) = m * a.2 := by
  simp only [boundaryCoordinate, word₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul,
    map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod, LinearMap.snd_apply, smul_eq_mul]

private lemma swap_word : S w = v := by
  have he : (fun i : Fin 2 =>
      (Fin.cons eL (fun _ : Fin 1 => eR) : Fin 2 → A) (τ.symm i)) =
      (Fin.cons eR (fun _ : Fin 1 => eL) : Fin 2 → A) := by
    funext i
    fin_cases i <;> simp [τ, Equiv.swap_apply_def]
  simpa only [he] using TensorPower.coefficientPermutationRepresentation_tprod
    (k := ℚ) (M := ℚ) (V := A) 2 τ 1 (Fin.cons eL (fun _ : Fin 1 => eR))
private lemma identity_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
  intro h
  have hx := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  have h01 : (0 : Fin 2) = 1 := by simpa [τ] using hx
  exact (by decide : (0 : Fin 2) ≠ 1) h01
private lemma permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, identity_ne_swap]
private lemma rational_single (σ : Equiv.Perm (Fin 2)) (c : ℚ) :
    TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := A) 2
        (MonoidAlgebra.single σ c) =
      c • TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := ℚ) (V := A) 2 σ := by
  simpa only [_root_.Algebra.algebraMap_self_apply] using
    TensorPower.coefficientRationalPermutationAction_single
      (k := ℚ) (M := ℚ) (V := A) 2 σ c

private lemma top_word : P 2 w = (1 / 2 : ℚ) • (w - v) := by
  classical
  have hs : τ.sign = (-1 : ℤˣ) := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have hsQ : ((τ.sign : ℤ) : ℚ) = -1 := by rw [hs]; rfl
  have hg : (∑ σ : Equiv.Perm (Fin 2), MonoidAlgebra.single σ ((σ.sign : ℤ) : ℚ)) =
      MonoidAlgebra.single 1 1 - MonoidAlgebra.single τ 1 := by
    rw [permutations_two, Finset.sum_pair identity_ne_swap]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, hsQ,
      MonoidAlgebra.single_neg, sub_eq_add_neg]
  change TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := A) 2
      (Equiv.Perm.eulerianElement 2 2) w = _
  rw [Equiv.Perm.eulerianElement_top, hg,
    TensorPower.coefficientRationalPermutationAction_smul, map_sub, rational_single,
    rational_single, map_one]
  simp only [one_smul, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, swap_word]
  norm_num
private lemma zero_weight : P 0 = 0 := by
  classical
  have he : Equiv.Perm.eulerianElement 2 0 = 0 := by
    unfold Equiv.Perm.eulerianElement
    simp_rw [Equiv.Perm.eulerianCoefficient_zero_weight 2 _ (by decide),
      MonoidAlgebra.single_zero]
    exact Finset.sum_const_zero
  change TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := A) 2
    (Equiv.Perm.eulerianElement 2 0) = 0
  rw [he, map_zero]
private lemma lower_word : P 1 w = (1 / 2 : ℚ) • (w + v) := by
  have hs := congrArg (fun f : Module.End ℚ C₂ => f w)
    (coefficientEulerian_projector_laws ℚ A ℚ 2).1
  have hsum : P 1 w + P 2 w = w := by
    simpa [Fin.sum_univ_succ, zero_weight] using hs
  have h : P 1 w = w - P 2 w := eq_sub_of_add_eq hsum
  rw [top_word] at h
  exact h.trans (by module)
private lemma convolution_word : Λ 2 w = (3 : ℚ) • w - v := by
  have hs := congrArg (fun f : Module.End ℚ C₂ => f w)
    (rationalConvolutionOperator_eq_sum ℚ A ℚ 2 2)
  have h : Λ 2 w = (2 : ℚ) • P 1 w + (4 : ℚ) • P 2 w := by
    norm_num [Fin.sum_univ_succ, zero_weight] at hs
    exact hs
  rw [lower_word, top_word] at h
  exact h.trans (by module)

private lemma boundary_pair (m : ℚ) (a b : A) :
    d (word m a b) = word₁ (a.1 * m) b - word₁ m (a * b) + word₁ (b.1 * m) a := by
  letI := Module.oppositeOfCommutingAction A ℚ
  letI := Module.oppositeOfCommutingAction_actionsComm A ℚ
  letI := Module.oppositeOfCommutingAction_smulComm A ℚ (R := ℚ)
  letI := Module.oppositeOfCommutingAction_isScalarTower A ℚ (R := ℚ)
  let t : Fin 2 → A := Fin.cons a (fun _ : Fin 1 => b)
  have hfirst : ModuleCat.Algebra.Hochschild.faceValue ℚ A ℚ 1 0 m t =
      word₁ (a.1 * m) b := rfl
  have ht : ModuleCat.Algebra.Hochschild.hochschildMulAdjacent 0 t =
      (fun _ : Fin 1 => a * b) := by
    funext i
    fin_cases i
    rfl
  have hlast : ModuleCat.Algebra.Hochschild.hochschildDropLast t =
      (fun _ : Fin 1 => a) := by
    funext i
    fin_cases i
    rfl
  have hmiddle : ModuleCat.Algebra.Hochschild.faceValue ℚ A ℚ 1 1 m t = word₁ m (a * b) := by
    change m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (ModuleCat.Algebra.Hochschild.hochschildMulAdjacent 0 t) = _
    rw [ht]
  have hend : ModuleCat.Algebra.Hochschild.faceValue ℚ A ℚ 1 2 m t = word₁ (b.1 * m) a := by
    change (b.1 * m) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
      (ModuleCat.Algebra.Hochschild.hochschildDropLast t) = _
    rw [hlast]
  dsimp only [d, ModuleCat.Algebra.Hochschild.Symmetric.chainComplex]
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d ℚ A ℚ 1]
  have h := ModuleCat.Algebra.Hochschild.boundary_tprod ℚ A ℚ 1 m t
  rw [Fin.sum_univ_three] at h
  have htwo : (-1 : ℤ) ^ (2 : Fin 3).val = 1 := by decide
  simp only [hfirst, hmiddle, hend, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, htwo, one_smul, neg_one_smul] at h
  have htyped :
      (show C₁ from (ModuleCat.Algebra.Hochschild.boundary ℚ A ℚ 1).hom (word m a b)) =
        word₁ (a.1 * m) b + -word₁ m (a * b) + word₁ (b.1 * m) a := by
    convert h using 1 <;> rfl
  rw [sub_eq_add_neg]
  convert htyped using 1 <;> rfl
private lemma boundary_word : d w = word₁ 1 eR := by
  rw [boundary_pair]
  have hprod : eL * eR = (0 : A) := by
    apply Prod.ext <;> norm_num [eL, eR]
  have hzero : word₁ 1 (0 : A) = 0 := by
    change (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (0 : Fin 1 → A) = 0
    have hz : PiTensorProduct.tprod ℚ (0 : Fin 1 → A) = 0 :=
      (PiTensorProduct.tprod ℚ).map_coord_zero (0 : Fin 1) rfl
    rw [hz, TensorProduct.tmul_zero]
  simpa only [eL, eR, Prod.fst, mul_one, hprod, mul_zero, zero_mul,
    hzero, TensorProduct.zero_tmul, sub_zero, add_zero]
private lemma boundary_reversed : d v = word₁ 1 eR := by
  rw [boundary_pair]
  have hprod : eR * eL = (0 : A) := by
    apply Prod.ext <;> norm_num [eL, eR]
  have hzero : word₁ 1 (0 : A) = 0 := by
    change (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (0 : Fin 1 → A) = 0
    have hz : PiTensorProduct.tprod ℚ (0 : Fin 1 → A) = 0 :=
      (PiTensorProduct.tprod ℚ).map_coord_zero (0 : Fin 1) rfl
    rw [hz, TensorProduct.tmul_zero]
  simpa only [eL, eR, Prod.fst, mul_one, hprod, mul_zero, zero_mul,
    hzero, TensorProduct.zero_tmul, sub_self, zero_add, add_zero]
private lemma boundary_left_value : boundaryCoordinate (d (Λ 2 w)) = (2 : ℚ) := by
  simp only [convolution_word, map_sub, map_smul, boundary_word, boundary_reversed,
    boundaryCoordinate_word]
  norm_num [eR, smul_eq_mul]

example : Module.Projective A ℚ := coefficient_projective
example : ¬ Module.Free A ℚ := coefficient_not_free
example : (evaluate 0 1 (P 1 w), evaluate 1 0 (P 1 w)) = ((1 / 2 : ℚ), (1 / 2 : ℚ)) := by
  simp [lower_word, map_smul, map_add, evaluate_word, entry, eL, eR, smul_eq_mul]
example : (evaluate 0 1 (P 2 w), evaluate 1 0 (P 2 w)) = ((1 / 2 : ℚ), -(1 / 2 : ℚ)) := by
  simp [top_word, map_smul, map_sub, evaluate_word, entry, eL, eR, smul_eq_mul]
example : (evaluate 0 1 (Λ 2 w), evaluate 1 0 (Λ 2 w)) = ((3 : ℚ), (-1 : ℚ)) := by
  simp [convolution_word, map_smul, map_sub, evaluate_word, entry, eL, eR, smul_eq_mul]
example : boundaryCoordinate (d w) = (1 : ℚ) := by
  rw [boundary_word, boundaryCoordinate_word]
  norm_num [eR]
example : boundaryCoordinate (d (Λ 2 w)) = (2 : ℚ) := boundary_left_value
example : boundaryCoordinate (Λ 1 (d w)) = (2 : ℚ) := by
  have h := congrArg (fun f : C₂ →ₗ[ℚ] C₁ => boundaryCoordinate (f w))
    (rationalConvolutionOperator_boundary ℚ A ℚ 1 2)
  exact h.symm.trans boundary_left_value
example : evaluate 0 1 (((rationalConvolutionChainMap ℚ A ℚ 2).f 2).hom w) = (3 : ℚ) := by
  rw [rationalConvolutionChainMap_f]
  change evaluate 0 1 (Λ 2 w) = 3
  rw [convolution_word]
  simp [map_smul, map_sub, evaluate_word, entry, eL, eR, smul_eq_mul]

section ShuffleWeights

/-!
The unit regular word with tail eL and the coefficient-one word with tail eR
have weight one. Their signed shuffle is w − v, with coordinates (1, −1),
weight two and convolution eigenvalue four.
-/

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

private abbrev regularC₁ := ULift.{0} A ⊗[ℚ] TensorPower ℚ 1 A
private abbrev shuffleLeft : regularC₁ :=
  (ULift.up (1 : A)) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eL)
private abbrev shuffleRight : C₁ := word₁ 1 eR
private abbrev shuffleInput : regularC₁ ⊗[ℚ] C₁ := shuffleLeft ⊗ₜ[ℚ] shuffleRight
private abbrev shuffleProduct : C₂ := coefficientShufflePairingMap ℚ A ℚ 1 1 shuffleInput
private abbrev pairedConvolution : C₂ := coefficientShufflePairingMap ℚ A ℚ 1 1
  (TensorProduct.map (lambdaTwoOperator ℚ A (ULift.{0} A) 1)
    (lambdaTwoOperator ℚ A ℚ 1) shuffleInput)

private def oneOneShuffleEquiv :
    AlgebraicTopology.EilenbergZilber.Shuffle 1 1 ≃ Equiv.Perm (Fin 2) where
  toFun s := s.perm
  invFun σ := ⟨σ, by
    constructor <;> intro i j hij <;> exact (hij.ne (Subsingleton.elim i j)).elim⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

private lemma one_one_signed_element :
    Equiv.Perm.signedShuffleElement 1 1 =
      MonoidAlgebra.single 1 (1 : ℚ) - MonoidAlgebra.single τ 1 := by
  classical
  have hsum :
      (∑ s : AlgebraicTopology.EilenbergZilber.Shuffle 1 1,
        MonoidAlgebra.single s.perm ((s.perm.sign : ℤ) : ℚ)) =
      ∑ σ : Equiv.Perm (Fin 2), MonoidAlgebra.single σ ((σ.sign : ℤ) : ℚ) :=
    Fintype.sum_equiv oneOneShuffleEquiv _ _ (fun _ => rfl)
  have hs : τ.sign = (-1 : ℤˣ) :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have hsQ : ((τ.sign : ℤ) : ℚ) = -1 := by rw [hs]; rfl
  rw [Equiv.Perm.signedShuffleElement, hsum, permutations_two,
    Finset.sum_pair identity_ne_swap]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, hsQ,
    MonoidAlgebra.single_neg, sub_eq_add_neg]

private lemma shuffle_word : shuffleProduct = w - v := by
  have happend : Fin.append (fun _ : Fin 1 => eL) (fun _ : Fin 1 => eR) =
      (Fin.cons eL (fun _ : Fin 1 => eR) : Fin 2 → A) := by
    funext i
    fin_cases i <;> rfl
  have hmul :
      (TensorPower.mulEquiv (R := ℚ) (M := A) (n := 1) (m := 1)).toLinearMap
        (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eL) ⊗ₜ[ℚ]
          PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eR)) =
      PiTensorProduct.tprod ℚ (Fin.cons eL (fun _ : Fin 1 => eR)) := by
    have h := (TensorPower.gMul_def (R := ℚ) (M := A)
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eL))
      (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eR))).symm.trans
        (TensorPower.tprod_mul_tprod ℚ (fun _ : Fin 1 => eL) (fun _ : Fin 1 => eR))
    rw [happend] at h
    convert h using 1 <;> rfl
  have hraw : shuffleProduct = (1 : ℚ) ⊗ₜ[ℚ]
      TensorPower.signedShuffleEnd (k := ℚ) (V := A) 1 1
        (PiTensorProduct.tprod ℚ (Fin.cons eL (fun _ : Fin 1 => eR))) := by
    dsimp only [shuffleProduct, shuffleInput, shuffleLeft, shuffleRight, word₁]
    rw [coefficientShufflePairingMap_tmul]
    change ((1 : A) • (1 : ℚ)) ⊗ₜ[ℚ]
      TensorPower.signedShuffleProduct (k := ℚ) (V := A) 1 1
        (PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eL) ⊗ₜ[ℚ]
          PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eR)) = _
    rw [one_smul, TensorPower.signedShuffleProduct, LinearMap.comp_apply, hmul]
  have haction : TensorPower.coefficientRationalPermutationAction
      (k := ℚ) (M := ℚ) (V := A) 2 (Equiv.Perm.signedShuffleElement 1 1) w =
      (1 : ℚ) ⊗ₜ[ℚ] TensorPower.signedShuffleEnd (k := ℚ) (V := A) 1 1
        (PiTensorProduct.tprod ℚ (Fin.cons eL (fun _ : Fin 1 => eR))) := by
    rw [TensorPower.coefficientRationalPermutationAction_eq_map,
      TensorPower.rationalPermutationAction_signedShuffle (k := ℚ) (V := A) 1 1]
    simp only [w, word, TensorProduct.map_tmul, LinearMap.id_apply]
  calc
    shuffleProduct = TensorPower.coefficientRationalPermutationAction
        (k := ℚ) (M := ℚ) (V := A) 2 (Equiv.Perm.signedShuffleElement 1 1) w :=
      hraw.trans haction.symm
    _ = w - v := by
      rw [one_one_signed_element, map_sub, rational_single, rational_single, map_one]
      simp only [one_smul, LinearMap.sub_apply, one_apply_eq_self, swap_word]

private lemma shuffle_coordinates :
    (evaluate 0 1 shuffleProduct, evaluate 1 0 shuffleProduct) = ((1 : ℚ), (-1 : ℚ)) := by
  simp [shuffle_word, w, v, map_sub, evaluate_word, entry, eL, eR]

private lemma shuffle_nonzero : shuffleProduct ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst shuffle_coordinates
  rw [hz, map_zero] at h
  norm_num at h

private lemma degree_one_projector (T : Type) [AddCommGroup T] [Module ℚ T] [Module A T]
    [SMulCommClass ℚ A T] [IsScalarTower ℚ A T] :
    coefficientEulerianOperator ℚ A T 1 1 = LinearMap.id := by
  have h := (coefficientEulerian_projector_laws ℚ A T 1).1
  change (∑ i : Fin 2, coefficientEulerianOperator ℚ A T 1 i.val) = LinearMap.id at h
  rw [Fin.sum_univ_two] at h
  simpa only [Fin.val_zero, Fin.val_one,
    coefficientEulerian_zero_weight ℚ A T 1 (by decide), zero_add] using h

private lemma shuffle_left_weight :
    coefficientEulerianOperator ℚ A (ULift.{0} A) 1 1 shuffleLeft = shuffleLeft := by
  rw [degree_one_projector]
  rfl

private lemma shuffle_right_weight :
    coefficientEulerianOperator ℚ A ℚ 1 1 shuffleRight = shuffleRight := by
  rw [degree_one_projector]
  rfl

private lemma shuffle_weight_two : P 2 shuffleProduct = shuffleProduct := by
  have h := LinearMap.congr_fun
    (coefficientShuffle_projected_weight ℚ A ℚ 1 1 1 1) shuffleInput
  simpa only [shuffleInput, LinearMap.comp_apply, TensorProduct.map_tmul,
    shuffle_left_weight, shuffle_right_weight] using h

private lemma shuffle_weight_one : P 1 shuffleProduct = 0 := by
  have h := LinearMap.congr_fun
    (coefficientShuffle_projected_cross_zero ℚ A ℚ 1 1 1 1 1 (by decide)) shuffleInput
  simpa only [shuffleInput, LinearMap.comp_apply, TensorProduct.map_tmul,
    shuffle_left_weight, shuffle_right_weight, LinearMap.zero_apply] using h

private lemma shuffle_eigenvalue :
    lambdaTwoOperator ℚ A ℚ 2 shuffleProduct = (4 : ℚ) • shuffleProduct := by
  have h := LinearMap.congr_fun
    (coefficientShuffle_projected_eigenvalue ℚ A ℚ 1 1 1 1) shuffleInput
  have hfour : algebraMap ℚ ℚ ((2 : ℚ) ^ (1 + 1)) = (4 : ℚ) := by norm_num
  simpa only [shuffleInput, LinearMap.comp_apply, TensorProduct.map_tmul,
    shuffle_left_weight, shuffle_right_weight, LinearMap.smul_apply, hfour] using h

private lemma shuffle_convolution_square :
    lambdaTwoOperator ℚ A ℚ 2 shuffleProduct = pairedConvolution := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun
    (lambdaTwo_coefficientShufflePairingMap ℚ A ℚ 1 1) shuffleInput

example :
    (evaluate 0 1 shuffleProduct, evaluate 1 0 shuffleProduct) = ((1 : ℚ), (-1 : ℚ)) :=
  shuffle_coordinates

example : P 2 shuffleProduct = shuffleProduct := shuffle_weight_two

example : P 1 shuffleProduct = 0 := shuffle_weight_one

example :
    (evaluate 0 1 pairedConvolution, evaluate 1 0 pairedConvolution) = ((4 : ℚ), (-4 : ℚ)) ∧
      lambdaTwoOperator ℚ A ℚ 2 shuffleProduct = (4 : ℚ) • shuffleProduct := by
  refine ⟨?_, shuffle_eigenvalue⟩
  have hleft : evaluate 0 1 shuffleProduct = (1 : ℚ) :=
    congrArg Prod.fst shuffle_coordinates
  have hright : evaluate 1 0 shuffleProduct = (-1 : ℚ) :=
    congrArg Prod.snd shuffle_coordinates
  simp only [← shuffle_convolution_square, shuffle_eigenvalue, map_smul,
    hleft, hright, smul_eq_mul]
  norm_num

example : shuffleProduct ∈ LinearMap.range (P 2) ∧ shuffleProduct ≠ 0 := by
  refine ⟨?_, shuffle_nonzero⟩
  exact coefficientShuffle_mem_weight ℚ A ℚ 1 1 1 1 shuffleLeft shuffleRight
    ⟨shuffleLeft, shuffle_left_weight⟩ ⟨shuffleRight, shuffle_right_weight⟩

end ShuffleWeights

end EulerianProjectiveCoefficientTests
