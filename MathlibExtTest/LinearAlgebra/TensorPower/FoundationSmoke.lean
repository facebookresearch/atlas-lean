/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorPower.Cyclic
public import MathlibExt.LinearAlgebra.TensorPower.Insert
public import MathlibExt.LinearAlgebra.TensorPower.Snoc
public import MathlibExt.LinearAlgebra.TensorPower.Quotient
public import MathlibExt.LinearAlgebra.TensorAlgebra.NonUnitalLift
public import MathlibExt.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum

/-!
Ordered pure tensors over the stock module ℂ³ distinguish the sign in degree two
and the direction in degree three. The top-submodule quotient preserves degree zero
and kills a degree-one generator. Insertion, snoc, the actual augmentation-kernel
nonunital lift and the homogeneous-degree equivalence are tested on these generators.
-/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators

namespace TensorFoundationSmoke

private abbrev V := Fin 3 → ℂ
private def e (i : Fin 3) : V := fun j => if j = i then 1 else 0
private def word2 : Fin 2 → V := ![e 0, e 1]
private def word3 : Fin 3 → V := ![e 0, e 1, e 2]

private def coefficient {n : ℕ} (slots : Fin n → Fin 3) :
    TensorPower ℂ n V →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap
    (fun i => LinearMap.proj (slots i)))

private theorem coefficient_tprod {n : ℕ} (slots : Fin n → Fin 3) (a : Fin n → V) :
    coefficient slots (PiTensorProduct.tprod ℂ a) = ∏ i, a i (slots i) := by
  rw [coefficient, PiTensorProduct.lift.tprod]
  rfl

example : coefficient ![1, 0]
    (TensorPower.rotation ℂ V 1 (PiTensorProduct.tprod ℂ word2)) = 1 := by
  rw [TensorPower.rotation_tprod, coefficient_tprod]
  norm_num [word2, e, Fin.prod_univ_succ, finRotate_symm_apply]

example : coefficient ![1, 0]
    (TensorPower.cyclicOperator ℂ V 1 (PiTensorProduct.tprod ℂ word2)) = -1 := by
  rw [TensorPower.cyclicOperator_tprod, map_smul, coefficient_tprod]
  norm_num [word2, e, Fin.prod_univ_succ, finRotate_symm_apply]

example : coefficient ![2, 0, 1]
    (TensorPower.cyclicOperator ℂ V 2 (PiTensorProduct.tprod ℂ word3)) = 1 ∧
    coefficient ![1, 2, 0]
      (TensorPower.cyclicOperator ℂ V 2 (PiTensorProduct.tprod ℂ word3)) = 0 := by
  constructor <;> rw [TensorPower.cyclicOperator_tprod, map_smul, coefficient_tprod] <;>
    norm_num [word3, e, Fin.prod_univ_succ, finRotate_symm_apply]

example : coefficient ![0, 2, 1]
    (TensorPower.insert ℂ (1 : Fin 3) (e 2) (PiTensorProduct.tprod ℂ word2)) = 1 := by
  have hword :
      Fin.insertNth (α := fun _ : Fin 3 => V) (1 : Fin 3) (e 2) word2 =
        ![e 0, e 2, e 1] := by
    apply Fin.insertNth_eq_iff.mpr
    refine ⟨rfl, ?_⟩
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun i : Fin 0 => Fin.elim0 i) k) j
  rw [TensorPower.insert_tprod, coefficient_tprod, hword]
  norm_num [e, Fin.prod_univ_succ]

example : coefficient ![0, 1, 2]
    (TensorPower.snocEquiv ℂ V 2 (PiTensorProduct.tprod ℂ word2 ⊗ₜ[ℂ] e 2)) = 1 := by
  rw [TensorPower.snocEquiv_tmul, coefficient_tprod]
  norm_num [word2, e, Fin.prod_univ_succ, Fin.snoc]

private abbrev Top := (⊤ : Submodule ℂ V)
private def emptyWord : TensorPower ℂ 0 V :=
  PiTensorProduct.tprod ℂ (fun i : Fin 0 => Fin.elim0 i)

example : TensorPower.zeroEquiv ℂ (V ⧸ Top)
    (TensorPower.quotientEquiv Top 0 (Submodule.Quotient.mk emptyWord)) = 1 := by
  unfold emptyWord
  rw [TensorPower.quotientEquiv_mk_tprod]
  simp [TensorPower.zeroEquiv, PiTensorProduct.isEmptyEquiv_apply_tprod]

example : TensorPower.quotientEquiv Top 0 (Submodule.Quotient.mk emptyWord) ≠ 0 := by
  intro h
  have hv : TensorPower.zeroEquiv ℂ (V ⧸ Top)
      (TensorPower.quotientEquiv Top 0 (Submodule.Quotient.mk emptyWord)) = 1 := by
    unfold emptyWord
    rw [TensorPower.quotientEquiv_mk_tprod]
    simp [TensorPower.zeroEquiv, PiTensorProduct.isEmptyEquiv_apply_tprod]
  rw [h, map_zero] at hv
  exact zero_ne_one hv

example : TensorPower.quotientEquiv Top 1
    (Submodule.Quotient.mk (PiTensorProduct.tprod ℂ (fun _ : Fin 1 => e 0))) = 0 := by
  rw [TensorPower.quotientEquiv_mk_tprod]
  apply (PiTensorProduct.tprod ℂ).map_coord_zero (0 : Fin 1)
  exact (Submodule.Quotient.mk_eq_zero Top).2 Submodule.mem_top

private def generators : V →ₗ[ℂ] NonUnitalTensorAlgebra ℂ V :=
  (NonUnitalTensorAlgebra.ι ℂ V).comp (Complex.I • LinearMap.id)

example : NonUnitalTensorAlgebra.lift ℂ V generators
    (NonUnitalTensorAlgebra.ι ℂ V (e 0)) =
      NonUnitalTensorAlgebra.ι ℂ V (Complex.I • e 0) :=
  NonUnitalTensorAlgebra.lift_ι ℂ V generators (e 0)

example : NonUnitalTensorAlgebra.lift ℂ V generators
    (NonUnitalTensorAlgebra.ι ℂ V (e 0)) ≠ 0 := by
  rw [NonUnitalTensorAlgebra.lift_ι]
  change NonUnitalTensorAlgebra.ι ℂ V (Complex.I • e 0) ≠ 0
  intro h
  have hv : Complex.I • e 0 = (0 : V) :=
    (NonUnitalTensorAlgebra.ι_injective ℂ V) (by simpa using h)
  have hI : Complex.I = 0 := by
    simpa [e, Pi.smul_apply, smul_eq_mul] using congrArg (fun v : V => v 0) hv
  exact Complex.I_ne_zero hI

example : (1 : TensorAlgebra ℂ V) ∉ TensorAlgebra.augmentationKernel ℂ V :=
  TensorAlgebra.one_not_mem_augmentationKernel ℂ V

example : (TensorAlgebra.tensorPowerEquivDegree (R := ℂ) (M := V) 2).symm
    ((TensorAlgebra.tensorPowerEquivDegree (R := ℂ) (M := V) 2)
      (PiTensorProduct.tprod ℂ word2)) = PiTensorProduct.tprod ℂ word2 :=
  (TensorAlgebra.tensorPowerEquivDegree (R := ℂ) (M := V) 2).symm_apply_apply _

example : ((TensorAlgebra.tensorPowerEquivDegree (R := ℂ) (M := V) 2)
    (PiTensorProduct.tprod ℂ word2) : TensorAlgebra ℂ V) =
      TensorAlgebra.tprod ℂ V 2 word2 :=
  TensorAlgebra.tensorPowerEquivDegree_apply_coe 2 word2

end TensorFoundationSmoke
