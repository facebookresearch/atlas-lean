/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicBicomplexTrace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Fixed cyclic-trace values over a noncommutative algebra

The outer matrix cycle carries E01⊗E10 over Mat₂(ZMod6). The full boundary, truncated
boundary, signed rotation and norm retain their ordered coefficients. Empty matrix stages,
top-left zero extension and independent carrier lifting are included. The norm is also
checked on the module of linear maps k→k², using no multiplication on that module.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Matrix
open scoped TensorProduct BigOperators

namespace CyclicBicomplexTraceValueTests

private abbrev k := ZMod 6
private abbrev A := _root_.Matrix (Fin 2) (Fin 2) k
private def a : A := _root_.Matrix.single 0 1 1
private def b : A := _root_.Matrix.single 1 0 1
private def w01 : _root_.Matrix (Fin 2) (Fin 2) k := _root_.Matrix.single 0 1 1
private def w10 : _root_.Matrix (Fin 2) (Fin 2) k := _root_.Matrix.single 1 0 1

private abbrev word {V : Type*} [AddCommGroup V] [Module k V] (x y : V) :
    V ⊗[k] TensorPower k 1 V := x ⊗ₜ[k] PiTensorProduct.tprod k (fun _ => y)
private abbrev matrixWord {V : Type*} [AddCommGroup V] [Module k V] (x y : V) :
    _root_.Matrix (Fin 2) (Fin 2) V ⊗[k]
      TensorPower k 1 (_root_.Matrix (Fin 2) (Fin 2) V) :=
  w01.map (fun c => c • x) ⊗ₜ[k]
    PiTensorProduct.tprod k (fun _ => w10.map (fun c => c • y))

private theorem trace_word {V : Type*} [AddCommGroup V] [Module k V] (x y : V) :
    generalizedTrace k (Fin 2) 1 (matrixWord x y) = word x y := by
  have h := generalizedTrace_scaled k (Fin 2) 1 w01 (fun _ : Fin 1 => w10) x
    (fun _ : Fin 1 => y)
  have hw : _root_.Matrix.trace (w01 * (List.ofFn (fun _ : Fin 1 => w10)).prod) = (1 : k) := by
    norm_num [List.ofFn_succ, w01, w10, _root_.Matrix.single, _root_.Matrix.trace,
      _root_.Matrix.mul_apply, Fin.sum_univ_two]
  change generalizedTrace k (Fin 2) 1 (matrixWord x y) =
    _root_.Matrix.trace (w01 * (List.ofFn (fun _ : Fin 1 => w10)).prod) • word x y at h
  simpa only [hw, one_smul] using h

private theorem cyclic_word {V : Type*} [AddCommGroup V] [Module k V] (x y : V) :
    TensorPower.consCyclicOperator k V 1 (word x y) = -word y x := by
  have h := TensorPower.consCyclicOperator_tmul k V 1 (Fin.cons x (fun _ : Fin 1 => y))
  have hc : (fun i : Fin 1 => Fin.cons x (fun _ : Fin 1 => y) i.castSucc) =
      (fun _ : Fin 1 => x) := by
    funext i
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    rfl
  simpa only [Fin.tail_cons, pow_one, Fin.cons_succ, Fin.cons_zero, hc, neg_one_smul,
    word] using h

private theorem norm_word {V : Type*} [AddCommGroup V] [Module k V] (x y : V) :
    TensorPower.consNorm k V 1 (word x y) = word x y - word y x := by
  rw [TensorPower.consNorm_eq_sum]
  simp only [LinearMap.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, Module.End.one_apply, cyclic_word, sub_eq_add_neg]

private def entry (i j : Fin 2) : A →ₗ[k] k := (LinearMap.proj j).comp (LinearMap.proj i)
private def detector {V : Type*} [AddCommGroup V] [Module k V] (f g : V →ₗ[k] k) :
    V ⊗[k] TensorPower k 1 V →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map f
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 1) k).compLinearMap
      (fun _ => g))))
private theorem detector_word {V : Type*} [AddCommGroup V] [Module k V]
    (f g : V →ₗ[k] k) (x y : V) :
    detector f g (word x y) = f x * g y := by
  rw [detector, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    PiTensorProduct.lift.tprod]
  simp [word, MultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
private abbrev forward := detector (entry 0 1) (entry 1 0)
private abbrev reverse := detector (entry 1 0) (entry 0 1)
private def detector0 (i j : Fin 2) : NonUnital.chainLevel k A A 0 →ₗ[k] k :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map (entry i j)
    (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra k (Fin 0) k)))
private theorem detector0_tprod (i j : Fin 2) (x : A) (v : Fin 0 → A) :
    detector0 i j (x ⊗ₜ[k] PiTensorProduct.tprod k v) = x i j := by
  rw [detector0, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    PiTensorProduct.lift.tprod]
  simp [entry, MultilinearMap.mkPiAlgebra_apply]

private theorem target_b (i j : Fin 2) :
    detector0 i j (((NonUnital.bComplex k A).d 1 0).hom (word a b)) =
      (a * b) i j - (b * a) i j := by
  have hd := NonUnital.bComplex_d k A 0
  simp only [Fin.sum_univ_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at hd
  have h := ConcreteCategory.congr_hom hd (word a b)
  change ((NonUnital.bComplex k A).d 1 0).hom (word a b) =
    (NonUnital.regularFace k A 0 0).hom (word a b) -
      (NonUnital.regularFace k A 0 (Fin.last 1)).hom (word a b) at h
  dsimp only [word] at h
  rw [NonUnital.regularFace_first_tprod, NonUnital.regularFace_last_tprod] at h
  exact (congrArg (detector0 i j) h).trans (by rw [map_sub, detector0_tprod, detector0_tprod])

private theorem target_bPrime (i j : Fin 2) :
    detector0 i j (((NonUnital.bPrimeComplex k A).d 1 0).hom (word a b)) = (a * b) i j := by
  have hd := NonUnital.bPrimeComplex_d k A 0
  simp only [Fin.sum_univ_one, pow_zero, one_zsmul] at hd
  have h := ConcreteCategory.congr_hom hd (word a b)
  change ((NonUnital.bPrimeComplex k A).d 1 0).hom (word a b) =
    (NonUnital.regularFace k A 0 0).hom (word a b) at h
  dsimp only [word] at h
  rw [NonUnital.regularFace_first_tprod] at h
  exact (congrArg (detector0 i j) h).trans (detector0_tprod i j _ _)

private theorem trace_b_value : detector0 1 1 (generalizedTrace k (Fin 2) 0
    (((NonUnital.bComplex k (_root_.Matrix (Fin 2) (Fin 2) A)).d 1 0).hom
      (matrixWord a b))) = (-1 : k) := by
  have h := DFunLike.congr_fun (trace_regularBoundary k A 2 0) (matrixWord a b)
  change generalizedTrace k (Fin 2) 0 _ =
    ((NonUnital.bComplex k A).d 1 0).hom (generalizedTrace k (Fin 2) 1 (matrixWord a b)) at h
  rw [trace_word] at h
  have hv := congrArg (detector0 1 1) h
  rw [target_b] at hv
  norm_num [a, b, _root_.Matrix.single, _root_.Matrix.mul_apply, Fin.sum_univ_two] at hv
  exact hv

private theorem trace_bPrime_value : detector0 1 1 (generalizedTrace k (Fin 2) 0
    (((NonUnital.bPrimeComplex k (_root_.Matrix (Fin 2) (Fin 2) A)).d 1 0).hom
      (matrixWord a b))) = (0 : k) := by
  have h := DFunLike.congr_fun (generalizedTrace_bPrime k A 2 0) (matrixWord a b)
  change generalizedTrace k (Fin 2) 0 _ =
    ((NonUnital.bPrimeComplex k A).d 1 0).hom (generalizedTrace k (Fin 2) 1 (matrixWord a b)) at h
  rw [trace_word] at h
  have hv := congrArg (detector0 1 1) h
  rw [target_bPrime] at hv
  norm_num [a, b, _root_.Matrix.single, _root_.Matrix.mul_apply, Fin.sum_univ_two] at hv
  exact hv

private def targetCell (p q : ℕ) (_h : p + q = 1) :
    ((NonUnital.cyclicBicomplex k A).X p).X q ⟶ ModuleCat.of k k := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 1
    · subst q
      exact ModuleCat.ofHom forward
    · exact 0
  · exact 0
private def projection : (NonUnital.cyclicTotal k A).X 1 ⟶ ModuleCat.of k k :=
  (NonUnital.cyclicBicomplex k A).totalDesc targetCell
private abbrev sourceI :=
  (NonUnital.cyclicBicomplex k (_root_.Matrix (Fin 2) (Fin 2) A)).ιTotal
    (ComplexShape.down ℕ) 0 1 1 rfl
private abbrev targetI :=
  (NonUnital.cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 0 1 1 rfl
private theorem target_projection : targetI ≫ projection = ModuleCat.ofHom forward := by
  dsimp only [targetI, projection]
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [targetCell, dif_pos rfl]

private theorem forward_word : forward (word a b) = 1 := by
  rw [detector_word]
  norm_num [entry, a, b, _root_.Matrix.single]
private theorem reverse_word : reverse (word a b) = 0 := by
  rw [detector_word]
  norm_num [entry, a, b, _root_.Matrix.single]

private theorem total_value : projection.hom (((cyclicTotalTrace k A 2).f 1).hom
    (sourceI.hom (matrixWord a b))) = 1 := by
  have h := ConcreteCategory.congr_hom (ι_cyclicTotalTrace k A 2 0 1 1 rfl) (matrixWord a b)
  change ((cyclicTotalTrace k A 2).f 1).hom (sourceI.hom (matrixWord a b)) =
    targetI.hom (generalizedTrace k (Fin 2) 1 (matrixWord a b)) at h
  rw [trace_word] at h
  have hp := ConcreteCategory.congr_hom target_projection (word a b)
  change projection.hom (targetI.hom (word a b)) = forward (word a b) at hp
  exact (congrArg projection.hom h).trans (hp.trans forward_word)

-- This module has no multiplication; only evaluation of linear maps is used.
private abbrev V := k →ₗ[k] (k × k)
private def v0 : V := LinearMap.inl k k k
private def v1 : V := LinearMap.inr k k k
private def evaluation0 : V →ₗ[k] k where
  toFun f := (f 1).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def evaluation1 : V →ₗ[k] k where
  toFun f := (f 1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private abbrev moduleDetector := detector evaluation0 evaluation1

-- Closed outer matrix edges retain the actual noncommutative inner word.
example : a * b ≠ b * a := by
  intro h
  have hv := congrArg (fun m : A => m 0 0) h
  norm_num [a, b, _root_.Matrix.single, _root_.Matrix.mul_apply, Fin.sum_univ_two] at hv
example : forward ((((cyclicBicomplexTrace k A 2).f 0).f 1).hom (matrixWord a b)) =
    (1 : k) := by
  rw [cyclicBicomplexTrace_f_f, ModuleCat.hom_ofHom, trace_word]
  exact forward_word
example : detector0 1 1 (generalizedTrace k (Fin 2) 0
    (((NonUnital.bComplex k (_root_.Matrix (Fin 2) (Fin 2) A)).d 1 0).hom
      (matrixWord a b))) = (-1 : k) := trace_b_value
example : detector0 1 1 (generalizedTrace k (Fin 2) 0
    (((NonUnital.bPrimeComplex k (_root_.Matrix (Fin 2) (Fin 2) A)).d 1 0).hom
      (matrixWord a b))) = (0 : k) := trace_bPrime_value

example : reverse (generalizedTrace k (Fin 2) 1
    (TensorPower.consCyclicOperator k (_root_.Matrix (Fin 2) (Fin 2) A) 1
      (matrixWord a b))) = (-1 : k) := by
  have h := DFunLike.congr_fun (generalizedTrace_cyclic k A (Fin 2) 1) (matrixWord a b)
  change TensorPower.consCyclicOperator k A 1 (generalizedTrace k (Fin 2) 1 _) = _ at h
  rw [trace_word, cyclic_word] at h
  rw [← h, map_neg, detector_word]
  norm_num [entry, a, b, _root_.Matrix.single]

example : forward (generalizedTrace k (Fin 2) 1
    (TensorPower.consNorm k (_root_.Matrix (Fin 2) (Fin 2) A) 1 (matrixWord a b))) =
    (1 : k) := by
  have h := DFunLike.congr_fun (generalizedTrace_norm k A 2 1) (matrixWord a b)
  change generalizedTrace k (Fin 2) 1 _ =
    TensorPower.consNorm k A 1 (generalizedTrace k (Fin 2) 1 (matrixWord a b)) at h
  rw [trace_word, norm_word] at h
  rw [h, map_sub, forward_word]
  change (1 : k) - forward (word b a) = 1
  rw [detector_word]
  norm_num [entry, a, b, _root_.Matrix.single]

-- The same norm law is instantiated with a module, without Ring or Mul assumptions.
example : moduleDetector (generalizedTrace k (Fin 2) 1
    (TensorPower.consNorm k (_root_.Matrix (Fin 2) (Fin 2) V) 1 (matrixWord v0 v1))) =
    (1 : k) := by
  have h := DFunLike.congr_fun (generalizedTrace_norm k V 2 1) (matrixWord v0 v1)
  change generalizedTrace k (Fin 2) 1 _ =
    TensorPower.consNorm k V 1 (generalizedTrace k (Fin 2) 1 (matrixWord v0 v1)) at h
  rw [trace_word, norm_word] at h
  rw [h, map_sub, detector_word, detector_word]
  norm_num [evaluation0, evaluation1, v0, v1, LinearMap.inl_apply, LinearMap.inr_apply]

example : projection.hom (((cyclicTotalTrace k A 2).f 1).hom
    (sourceI.hom (matrixWord a b))) = (1 : k) := total_value

private abbrev extendCell := ((NonUnital.cyclicBicomplexHom
  (_root_.Matrix.zeroExtendAlgHom (k := k) (A := A) (by decide : 2 ≤ 3))).f 0).f 1
private abbrev extendTotal := (NonUnital.cyclicTotalHom
  (_root_.Matrix.zeroExtendAlgHom (k := k) (A := A) (by decide : 2 ≤ 3))).f 1

example : forward ((((cyclicBicomplexTrace k A 3).f 0).f 1).hom
    (extendCell.hom (matrixWord a b))) = (1 : k) := by
  have h := congrArg (fun f => (f.f 0).f 1)
    (cyclicBicomplex_zeroExtend_trace k A (by decide : 2 ≤ 3))
  have hv := ConcreteCategory.congr_hom h (matrixWord a b)
  rw [hv, cyclicBicomplexTrace_f_f, ModuleCat.hom_ofHom, trace_word]
  exact forward_word

example : projection.hom (((cyclicTotalTrace k A 3).f 1).hom
    (extendTotal.hom (sourceI.hom (matrixWord a b)))) = (1 : k) := by
  have h := congrArg (fun f => f.f 1) (cyclicTotal_zeroExtend_trace k A (by decide : 2 ≤ 3))
  have hv := ConcreteCategory.congr_hom h (sourceI.hom (matrixWord a b))
  rw [hv]
  exact total_value

example : (((cyclicBicomplexTrace k A 0).f 0).f 0).hom
    (0 : NonUnital.chainLevel k (_root_.Matrix (Fin 0) (Fin 0) A)
      (_root_.Matrix (Fin 0) (Fin 0) A) 0) = 0 := by
  have h := congrArg (fun f => (f.f 0).f 0) (cyclicBicomplexTrace_zero k A)
  rw [h]
  rfl

private abbrev U := ModuleCat.uliftFunctor.{1, 0} k
private abbrev sourceLift := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k (_root_.Matrix (Fin 2) (Fin 2) A))
private abbrev targetLift := ((U.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
  (ComplexShape.down ℕ)).obj (NonUnital.cyclicBicomplex k A)

example : ((((cyclicBicomplexTraceAtHeight.{0, 0, 1} k A 2).f 0).f 1).hom
    (ULift.up (matrixWord a b))).down = word a b := by
  rw [cyclicBicomplexTraceAtHeight_f_f_up, trace_word]
  rfl

example : ((cyclicTotalTraceAtHeight.{0, 0, 1} k A 2).f 1).hom
    ((sourceLift.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl).hom (ULift.up (matrixWord a b))) =
    (targetLift.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl).hom (ULift.up (word a b)) := by
  have h := ConcreteCategory.congr_hom
    (ι_cyclicTotalTraceAtHeight.{0, 0, 1} k A 2 0 1 1 rfl) (ULift.up (matrixWord a b))
  rw [cyclicBicomplexTraceAtHeight_f_f_up, trace_word] at h
  exact h

end CyclicBicomplexTraceValueTests
