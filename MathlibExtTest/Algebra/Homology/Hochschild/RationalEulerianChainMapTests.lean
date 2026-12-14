/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.EulerianChainMaps
import MathlibExt.LinearAlgebra.TensorPower.EulerianAntisymmetrization
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Fintype.Perm
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Module
meta import Mathlib.Tactic.NormNum

/-!
# Rational Eulerian chain maps on distinct ordered tensor factors

For A = ℚ×ℚ and its first-factor coefficient module ℚ, the independently formed
word 1⊗eL⊗eR has ordered/reversed coordinates (1,0). The public Eulerian chain maps
in degree two have coordinates (1/2,1/2) in weight one and (1/2,−1/2) in weight two.
Their outputs are nonzero and distinct. Full-cut convolution has coordinates (3,−1).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct BigOperators

namespace RationalEulerianChainMapTests

private abbrev A := ℚ × ℚ
local instance : Module A ℚ := Module.compHom ℚ (RingHom.fst ℚ ℚ)
local instance : IsScalarTower ℚ A ℚ where
  smul_assoc r a m := mul_assoc r a.1 m
local instance : SMulCommClass ℚ A ℚ where
  smul_comm r a m := mul_left_comm r a.1 m

private abbrev C₂ := ℚ ⊗[ℚ] TensorPower ℚ 2 A
private abbrev eL : A := (1, 0)
private abbrev eR : A := (0, 1)
private abbrev word (m : ℚ) (a b : A) : C₂ :=
  m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (Fin.cons a (fun _ : Fin 1 => b))
private abbrev w := word 1 eL eR
private abbrev v := word 1 eR eL
private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private abbrev S : Module.End ℚ C₂ :=
  TensorPower.coefficientPermutationRepresentation (k := ℚ) (M := ℚ) (V := A) 2 τ
private abbrev P (i : ℕ) := coefficientEulerianOperator ℚ A ℚ 2 i
private abbrev Λ := lambdaTwoOperator ℚ A ℚ 2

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
private lemma convolution_word : Λ w = (3 : ℚ) • w - v := by
  have hs := congrArg (fun f : Module.End ℚ C₂ => f w)
    (lambdaTwoOperator_eq_sum ℚ A ℚ 2)
  have h : Λ w = (2 : ℚ) • P 1 w + (4 : ℚ) • P 2 w := by
    norm_num [Fin.sum_univ_succ, zero_weight] at hs
    exact hs
  rw [lower_word, top_word] at h
  exact h.trans (by module)

private abbrev E (i : ℕ) : Module.End ℚ C₂ := ((eulerianChainMap ℚ A ℚ i).f 2).hom
private lemma component (i : ℕ) : E i = P i := eulerianChainMap_f ℚ A ℚ 2 i
private lemma weight_one : E 1 w = (1 / 2 : ℚ) • (w + v) := by
  rw [component]
  exact lower_word
private lemma weight_two : E 2 w = (1 / 2 : ℚ) • (w - v) := by
  rw [component]
  exact top_word
private lemma one_coordinates :
    (evaluate 0 1 (E 1 w), evaluate 1 0 (E 1 w)) = ((1 / 2 : ℚ), (1 / 2 : ℚ)) := by
  rw [weight_one]
  simp [map_smul, map_add, evaluate_word, entry, eL, eR, smul_eq_mul]
private lemma two_coordinates :
    (evaluate 0 1 (E 2 w), evaluate 1 0 (E 2 w)) = ((1 / 2 : ℚ), (-1 / 2 : ℚ)) := by
  rw [weight_two]
  simp [map_smul, map_sub, evaluate_word, entry, eL, eR, smul_eq_mul]
  norm_num

example : (evaluate 0 1 w, evaluate 1 0 w) = ((1 : ℚ), (0 : ℚ)) := by
  simp [evaluate_word, entry, eL, eR]
example : Λ w = (3 : ℚ) • w - v := convolution_word
example : E 1 w = (1 / 2 : ℚ) • (w + v) := weight_one
example : E 2 w = (1 / 2 : ℚ) • (w - v) := weight_two
example : (evaluate 0 1 (E 1 w), evaluate 1 0 (E 1 w)) = ((1 / 2 : ℚ), (1 / 2 : ℚ)) :=
  one_coordinates
example : (evaluate 0 1 (E 2 w), evaluate 1 0 (E 2 w)) = ((1 / 2 : ℚ), (-1 / 2 : ℚ)) :=
  two_coordinates
example : E 1 w ≠ E 2 w := by
  intro h
  have hv := congrArg (evaluate 1 0) h
  have h1 : evaluate 1 0 (E 1 w) = (1 / 2 : ℚ) := congrArg Prod.snd one_coordinates
  have h2 : evaluate 1 0 (E 2 w) = (-1 / 2 : ℚ) := congrArg Prod.snd two_coordinates
  rw [h1, h2] at hv
  norm_num at hv
example : E 1 w ≠ 0 ∧ E 2 w ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg (evaluate 0 1) h
    have h1 : evaluate 0 1 (E 1 w) = (1 / 2 : ℚ) := congrArg Prod.fst one_coordinates
    rw [h1, map_zero] at hv
    norm_num at hv
  · intro h
    have hv := congrArg (evaluate 0 1) h
    have h2 : evaluate 0 1 (E 2 w) = (1 / 2 : ℚ) := congrArg Prod.fst two_coordinates
    rw [h2, map_zero] at hv
    norm_num at hv

private abbrev C₁ := ℚ ⊗[ℚ] TensorPower ℚ 1 A
private abbrev tailR : C₁ := (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eR)
private abbrev boundary : C₂ →ₗ[ℚ] C₁ := ((chainComplex ℚ A ℚ).d 2 1).hom
private abbrev oneFactor : C₁ ≃ₗ[ℚ] A :=
  (TensorProduct.lid ℚ (TensorPower ℚ 1 A)) ≪≫ₗ
    PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0

private theorem oneFactor_word (m : ℚ) (t : Fin 1 → A) :
    oneFactor (m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ t) = m • t 0 := by
  simp only [oneFactor, LinearEquiv.trans_apply, TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

private theorem boundary_coordinates (m : ℚ) (a b : A) :
    oneFactor (boundary (word m a b)) =
      (a.1 * m) • b - m • (a * b) + (b.1 * m) • a := by
  haveI := Module.oppositeOfCommutingAction A ℚ
  haveI := Module.oppositeOfCommutingAction_actionsComm A ℚ
  haveI := Module.oppositeOfCommutingAction_smulComm A ℚ (R := ℚ)
  haveI := Module.oppositeOfCommutingAction_isScalarTower A ℚ (R := ℚ)
  change oneFactor (((ModuleCat.Algebra.Hochschild.chainComplex ℚ A ℚ).d 2 1).hom
    (m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (Fin.cons a (fun _ : Fin 1 => b)))) = _
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d,
    ModuleCat.Algebra.Hochschild.boundary_tprod]
  have hd : ModuleCat.Algebra.Hochschild.hochschildDropFirst
      (Fin.cons a (fun _ : Fin 1 => b)) = fun _ : Fin 1 => b := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hl : ModuleCat.Algebra.Hochschild.hochschildDropLast
      (Fin.cons a (fun _ : Fin 1 => b)) = fun _ : Fin 1 => a := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hm : ModuleCat.Algebra.Hochschild.hochschildMulAdjacent 0
      (Fin.cons a (fun _ : Fin 1 => b)) = fun _ : Fin 1 => a * b := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [ModuleCat.Algebra.Hochschild.hochschildMulAdjacent]
  simp only [map_sum, map_zsmul, Fin.sum_univ_succ, Fin.sum_univ_zero,
    ModuleCat.Algebra.Hochschild.faceValue, Fin.cases_zero, Fin.cases_succ,
    Fin.lastCases_last, Fin.lastCases_castSucc, hd, hl, hm, oneFactor_word,
    Fin.cons_zero, Fin.cons_one, pow_zero, pow_one, pow_two, one_smul,
    neg_one_smul, add_zero, sub_eq_add_neg]
  rfl

private theorem boundary_w : boundary w = tailR := by
  apply oneFactor.injective
  rw [boundary_coordinates, oneFactor_word]
  norm_num [eL, eR]

private theorem boundary_v : boundary v = tailR := by
  apply oneFactor.injective
  rw [boundary_coordinates, oneFactor_word]
  norm_num [eL, eR]

example : tailR ≠ 0 := by
  intro h
  have hv := congrArg (fun x => (oneFactor x).2) h
  rw [oneFactor_word, map_zero] at hv
  norm_num [eR] at hv

example : ((chainComplex ℚ A ℚ).d 2 1).hom (E 1 w) = tailR := by
  rw [weight_one, map_smul, map_add, boundary_w, boundary_v]
  module

example : ((chainComplex ℚ A ℚ).d 2 1).hom (E 2 w) = 0 := by
  rw [weight_two, map_smul, map_sub, boundary_w, boundary_v, sub_self, smul_zero]

example : ((chainComplex ℚ A ℚ).d 2 1).hom (E 2 w) =
    ((eulerianChainMap ℚ A ℚ 2).f 1).hom (((chainComplex ℚ A ℚ).d 2 1).hom w) :=
  ConcreteCategory.congr_hom ((eulerianChainMap ℚ A ℚ 2).comm 2 1) w

end RationalEulerianChainMapTests
