/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorPower.EulerianRationalFamilyActions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Omega

/-!
# Degree-two Eulerian projectors on ordered tensor words

The coefficient is ℚ and the tensor factors are ℚ², with independent vectors x and y.
On 1 ⊗ x ⊗ y, the weight-one projector has xy and yx coordinates (1/2,1/2),
and the weight-two projector has coordinates (1/2,−1/2). Both images are nonzero.
The actual rational family at 2 has coordinates (3,−1), and acts on these
nonzero projector images with the different scalars 2 and 4.

Every coordinate is read on the coefficient tensor itself, before taking any quotient.
-/

noncomputable section

open scoped BigOperators TensorProduct

namespace MathlibExtTest.DegreeTwoEulerianProjectors

private abbrev V := Fin 2 → ℚ
private abbrev T := ℚ ⊗[ℚ] TensorPower ℚ 2 V
private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
private def x : V := fun i => if i = 0 then 1 else 0
private def y : V := fun i => if i = 1 then 1 else 0
private abbrev word (a b : V) : T :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i : Fin 2 => if i = 0 then a else b)
private abbrev input : T := word x y
private abbrev reversed : T := word y x
private abbrev act : MonoidAlgebra ℚ (Equiv.Perm (Fin 2)) →+* Module.End ℚ T :=
  TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := V) 2
private abbrev projector (i : ℕ) : Module.End ℚ T := act (Equiv.Perm.eulerianElement 2 i)
private abbrev lambda : Module.End ℚ T := act (Equiv.Perm.eulerianLambda 2 2)

private def tailRead (i j : Fin 2) : TensorPower ℚ 2 V →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      (fun k : Fin 2 => LinearMap.proj (if k = 0 then i else j)))
private def read (i j : Fin 2) : T →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (tailRead i j))

private theorem read_word (i j : Fin 2) (a b : V) : read i j (word a b) = a i * b j := by
  simp [read, tailRead, word, MultilinearMap.compLinearMap_apply, Fin.prod_univ_two]

private theorem perm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
  classical
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hdistinct : σ (0 : Fin 2) ≠ σ 1 := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
  by_cases h0 : σ (0 : Fin 2) = 0
  · have h1 : σ (1 : Fin 2) = 1 := by omega
    left
    ext i
    fin_cases i <;> simp_all
  · have h0' : σ (0 : Fin 2) = 1 := by omega
    have h1 : σ (1 : Fin 2) = 0 := by omega
    right
    ext i
    fin_cases i <;> simp [τ, h0', h1]

private theorem one_ne_τ : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simpa [τ] using h0

private theorem element_zero : Equiv.Perm.eulerianElement 2 0 = 0 := by
  classical
  unfold Equiv.Perm.eulerianElement
  simp_rw [Equiv.Perm.eulerianCoefficient_zero_weight 2 _ (by decide)]
  simp

private theorem element_two : Equiv.Perm.eulerianElement 2 2 =
    MonoidAlgebra.single 1 (1 / 2 : ℚ) + MonoidAlgebra.single τ (-1 / 2 : ℚ) := by
  classical
  unfold Equiv.Perm.eulerianElement
  rw [perm_univ, Finset.sum_pair one_ne_τ]
  simp_rw [Equiv.Perm.eulerianCoefficient_top]
  norm_num [τ, Equiv.Perm.sign_swap]

private theorem element_one : Equiv.Perm.eulerianElement 2 1 =
    1 - Equiv.Perm.eulerianElement 2 2 := by
  have hsum : Equiv.Perm.eulerianElement 2 1 + Equiv.Perm.eulerianElement 2 2 = 1 := by
    simpa [Fin.sum_univ_succ, element_zero] using Equiv.Perm.sum_eulerianElement 2
  rw [← hsum]
  abel

private theorem act_smul (c : ℚ) (a : MonoidAlgebra ℚ (Equiv.Perm (Fin 2))) :
    act (c • a) = c • act a := by
  simpa [act] using TensorPower.coefficientRationalPermutationAction_smul
    (k := ℚ) (M := ℚ) (V := V) 2 c a

private theorem act_single_word (σ : Equiv.Perm (Fin 2)) (c : ℚ) (a : Fin 2 → V) :
    act (MonoidAlgebra.single σ c) ((1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ a) =
      c • ((1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun i => a (σ.symm i))) := by
  change TensorPower.coefficientRationalPermutationAction (k := ℚ) (M := ℚ) (V := V)
    2 (MonoidAlgebra.single σ c) ((1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ a) = _
  rw [TensorPower.coefficientRationalPermutationAction_eq_map,
    TensorPower.rationalPermutationAction_single, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.smul_apply, TensorPower.permutationRepresentation_tprod]
  simp [TensorProduct.tmul_smul]

private theorem projector_two_word :
    projector 2 input = (1 / 2 : ℚ) • input - (1 / 2 : ℚ) • reversed := by
  change act (Equiv.Perm.eulerianElement 2 2) input = _
  rw [element_two, map_add, LinearMap.add_apply, act_single_word, act_single_word]
  have hswap : (fun i : Fin 2 => if τ.symm i = 0 then x else y) =
      (fun i : Fin 2 => if i = 0 then y else x) := by
    funext i
    fin_cases i <;> simp [τ]
  simpa [word, input, reversed, hswap, sub_eq_add_neg]

private theorem projector_one_word :
    projector 1 input = (1 / 2 : ℚ) • input + (1 / 2 : ℚ) • reversed := by
  change act (Equiv.Perm.eulerianElement 2 1) input = _
  rw [element_one, map_sub, map_one, LinearMap.sub_apply]
  change input - projector 2 input = _
  rw [projector_two_word]
  have hhalf : input = (1 / 2 : ℚ) • input + (1 / 2 : ℚ) • input := by
    rw [← add_smul]
    norm_num
  calc
    input - ((1 / 2 : ℚ) • input - (1 / 2 : ℚ) • reversed) =
        ((1 / 2 : ℚ) • input + (1 / 2 : ℚ) • input) -
          ((1 / 2 : ℚ) • input - (1 / 2 : ℚ) • reversed) :=
      congrArg (fun z : T => z - ((1 / 2 : ℚ) • input - (1 / 2 : ℚ) • reversed)) hhalf
    _ = _ := by abel

private theorem projector_one_coordinates :
    read 0 1 (projector 1 input) = (1 / 2 : ℚ) ∧
      read 1 0 (projector 1 input) = (1 / 2 : ℚ) := by
  constructor <;> rw [projector_one_word] <;>
    norm_num [input, reversed, read_word, x, y]

private theorem projector_two_coordinates :
    read 0 1 (projector 2 input) = (1 / 2 : ℚ) ∧
      read 1 0 (projector 2 input) = (-1 / 2 : ℚ) := by
  constructor <;> rw [projector_two_word] <;>
    norm_num [input, reversed, read_word, x, y]

private theorem lambda_two : Equiv.Perm.eulerianLambda 2 2 =
    (2 : ℚ) • Equiv.Perm.eulerianElement 2 1 +
      (4 : ℚ) • Equiv.Perm.eulerianElement 2 2 := by
  rw [Equiv.Perm.eulerianLambda_eq_sum]
  norm_num [Fin.sum_univ_succ, element_zero]

private theorem lambda_read (i j : Fin 2) : read i j (lambda input) =
    2 * read i j (projector 1 input) + 4 * read i j (projector 2 input) := by
  change read i j (act (Equiv.Perm.eulerianLambda 2 2) input) = _
  rw [lambda_two, map_add, act_smul, act_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul]

example : read 0 1 (projector 1 input) = (1 / 2 : ℚ) ∧
    read 1 0 (projector 1 input) = (1 / 2 : ℚ) := projector_one_coordinates

example : read 0 1 (projector 2 input) = (1 / 2 : ℚ) ∧
    read 1 0 (projector 2 input) = (-1 / 2 : ℚ) := projector_two_coordinates

example : projector 1 input ≠ 0 ∧ projector 2 input ≠ 0 := by
  constructor
  · intro h
    have hv := projector_one_coordinates.1
    rw [h, map_zero] at hv
    norm_num at hv
  · intro h
    have hv := projector_two_coordinates.1
    rw [h, map_zero] at hv
    norm_num at hv

example : read 1 0 (projector 2 input) ≠ (1 / 2 : ℚ) ∧
    read 1 0 (projector 2 input) ≠ 0 := by
  rw [projector_two_coordinates.2]
  constructor <;> norm_num

example : read 0 1 (lambda input) = 3 ∧ read 1 0 (lambda input) = -1 := by
  constructor
  · rw [lambda_read, projector_one_coordinates.1, projector_two_coordinates.1]
    norm_num
  · rw [lambda_read, projector_one_coordinates.2, projector_two_coordinates.2]
    norm_num

example : read 0 1 (lambda (projector 1 input)) = 1 ∧
    read 0 1 (lambda (projector 2 input)) = 2 := by
  constructor
  · have h := LinearMap.congr_fun
      (TensorPower.coefficientEulerianLambda_comp_eulerian (k := ℚ) (M := ℚ) (V := V)
        2 1 2) input
    have hv : lambda (projector 1 input) = (2 : ℚ) • projector 1 input := by
      simpa [lambda, projector, act] using h
    rw [hv, map_smul, projector_one_coordinates.1]
    norm_num
  · have h := LinearMap.congr_fun
      (TensorPower.coefficientEulerianLambda_comp_eulerian (k := ℚ) (M := ℚ) (V := V)
        2 2 2) input
    have hv : lambda (projector 2 input) = (4 : ℚ) • projector 2 input := by
      simpa [lambda, projector, act] using h
    rw [hv, map_smul, projector_two_coordinates.1]
    norm_num

end MathlibExtTest.DegreeTwoEulerianProjectors
