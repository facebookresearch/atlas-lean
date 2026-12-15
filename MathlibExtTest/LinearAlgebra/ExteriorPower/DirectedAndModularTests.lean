/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorPower.DirectLimit
import MathlibExt.LinearAlgebra.ExteriorPower.Kernel
import MathlibExt.LinearAlgebra.ExteriorPower.DeletionBasis
import MathlibExt.LinearAlgebra.ExteriorPower.BalancedBaseChange
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Integral directed limits and modular exterior coordinates

A constant Nat-indexed lifted integral system uses the native Nat DecidableEq
at the module direct-limit interface. Its degree-one class of two is detected
through the canonical degree-one exterior equivalence and the limit lift.
A cross-universe projection has zero kernel in exterior degree zero.
Two lifts of its unit give the same nonzero descended quotient word.
Signed deletion is read in characteristic two, and balanced base change over
the map from integers to ZMod 4 retains the nonzero coefficient two.
Doubling an integral generator changes a balanced word from one to two;
both routes around the base-change naturality square give that same value.
-/

noncomputable section
open scoped TensorProduct BigOperators
namespace ExteriorDirectedTests
private abbrev U := ULift.{1} ℤ
private abbrev family (_ : ℕ) := U
private def step (i j : ℕ) (_ : i ≤ j) : family i →ₗ[ℤ] family j := LinearMap.id
private instance : DirectedSystem family (step · · ·) where
  map_self := by intros; rfl
  map_map := by intros; rfl
private abbrev L := _root_.DirectLimit family step
private def read : L →ₗ[ℤ] U :=
  _root_.DirectLimit.Module.lift ℤ ℕ family step
    (fun _ => (LinearMap.id : U →ₗ[ℤ] U)) (by intros; rfl)
private def E :
    Module.DirectLimit (fun i : ℕ => ⋀[ℤ]^1 (family i))
      (exteriorPower.directLimitTransition ℤ family step 1) ≃ₗ[ℤ] ⋀[ℤ]^1 L :=
  exteriorPower.directLimitEquivOfDecidableEq ℤ family step 1
private abbrev z :=
  Module.DirectLimit.of ℤ ℕ (fun i : ℕ => ⋀[ℤ]^1 (family i))
    (exteriorPower.directLimitTransition ℤ family step 1) 0
      (exteriorPower.ιMulti ℤ 1 (fun _ => (ULift.up 2 : U)))
private lemma E_z :
    E z = exteriorPower.ιMulti ℤ 1
      (fun _ => _root_.DirectLimit.Module.of ℤ ℕ family step 0 (ULift.up 2 : U)) := by
  change exteriorPower.directLimitComparisonOfDecidableEq ℤ family step 1 _ = _
  rw [exteriorPower.directLimitComparisonOfDecidableEq_of, exteriorPower.map_apply_ιMulti]
  rfl
example :
    read (exteriorPower.oneEquiv ℤ L (E z)) = (ULift.up 2 : U) ∧ z ≠ 0 := by
  have hz : read (exteriorPower.oneEquiv ℤ L (E z)) = (ULift.up 2 : U) := by
    rw [E_z, exteriorPower.oneEquiv_ιMulti]
    rfl
  refine ⟨hz, ?_⟩
  intro h
  have bad := congrArg (fun y => read (exteriorPower.oneEquiv ℤ L (E y))) h
  have bad' : (ULift.up 2 : U) = 0 := by simpa only [hz, map_zero] using bad
  exact (by decide : (2 : ℤ) ≠ 0) (congrArg ULift.down bad')
example :
    ExteriorAlgebra.directLimitEquiv ℤ family step
      (_root_.DirectLimit.Algebra.of (fun i => ExteriorAlgebra ℤ (family i))
        (ExteriorAlgebra.directLimitTransition ℤ family step) 0
          (ExteriorAlgebra.ι ℤ (ULift.up 2 : U))) =
      ExteriorAlgebra.ι ℤ
        (_root_.DirectLimit.Module.of ℤ ℕ family step 0 (ULift.up 2 : U)) := by
  rw [ExteriorAlgebra.directLimitEquiv_of, ExteriorAlgebra.map_apply_ι]
end ExteriorDirectedTests

namespace ExteriorKernelTests
private abbrev V := Fin 2 → ℤ
private abbrev U := ULift.{1} ℤ
private def projection : V →ₗ[ℤ] U :=
  (ULift.moduleEquiv : U ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    (LinearMap.proj 0 : V →ₗ[ℤ] ℤ)
private lemma projection_surjective : Function.Surjective projection := by
  intro x
  exact ⟨![x.down, 0], rfl⟩
example : LinearMap.ker (exteriorPower.map 0 projection) = ⊥ := by
  rw [exteriorPower.ker_exteriorPower_map projection projection_surjective,
    exteriorPower.kernelSlotWords_eq_span]
  have hempty :
      {x : ⋀[ℤ]^0 V | ∃ (v : Fin 0 → V) (i : Fin 0),
        projection (v i) = 0 ∧ x = exteriorPower.ιMulti ℤ 0 v} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, i, _⟩
    exact Fin.elim0 i
  rw [hempty, Submodule.span_empty]
private abbrev w := exteriorPower.ιMulti ℤ 1 (fun _ => (![0, 1] : V))
example : w ∈ exteriorPower.kernelSlotWords projection 1 ∧ w ≠ 0 := by
  constructor
  · rw [← exteriorPower.ker_exteriorPower_map projection projection_surjective]
    apply LinearMap.mem_ker.mpr
    apply (exteriorPower.oneEquiv ℤ U).injective
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_ιMulti, map_zero]
    rfl
  · intro h
    have bad := congrArg (exteriorPower.oneEquiv ℤ V) h
    rw [exteriorPower.oneEquiv_ιMulti, map_zero] at bad
    have bad' := congrArg (fun x : V => x 1) bad
    exact (by decide : (1 : ℤ) ≠ 0) bad'

private abbrev v0 : Fin 1 → V := fun _ => ![1, 0]
private abbrev v1 : Fin 1 → V := fun _ => ![1, 1]
private abbrev survivingWord : (⋀[ℤ]^1 V) ⧸ exteriorPower.kernelSlotWords projection 1 :=
  exteriorPower.descendedKernelWord projection projection_surjective 1
    (fun _ : Fin 1 => (ULift.up 1 : U))

private def quotientRead :
    ((⋀[ℤ]^1 V) ⧸ exteriorPower.kernelSlotWords projection 1) →ₗ[ℤ] (⋀[ℤ]^1 U) :=
  (exteriorPower.kernelSlotWords projection 1).liftQ (exteriorPower.map 1 projection)
    (exteriorPower.ker_exteriorPower_map projection projection_surjective 1).ge

example :
    survivingWord = (exteriorPower.kernelSlotWords projection 1).mkQ
        (exteriorPower.ιMulti ℤ 1 v0) ∧
      survivingWord = (exteriorPower.kernelSlotWords projection 1).mkQ
        (exteriorPower.ιMulti ℤ 1 v1) ∧ survivingWord ≠ 0 := by
  have h0 := exteriorPower.descendedKernelWord_comp projection projection_surjective 1 v0
  change survivingWord = (exteriorPower.kernelSlotWords projection 1).mkQ
    (exteriorPower.ιMulti ℤ 1 v0) at h0
  have h1 := exteriorPower.descendedKernelWord_comp projection projection_surjective 1 v1
  change survivingWord = (exteriorPower.kernelSlotWords projection 1).mkQ
    (exteriorPower.ιMulti ℤ 1 v1) at h1
  have hread : quotientRead survivingWord =
      exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => (ULift.up 1 : U)) := by
    rw [h0]
    change exteriorPower.map 1 projection (exteriorPower.ιMulti ℤ 1 v0) = _
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  refine ⟨h0, h1, ?_⟩
  intro h
  have bad := congrArg (fun z => exteriorPower.oneEquiv ℤ U (quotientRead z)) h
  have bad' : (ULift.up 1 : U) = 0 := by
    simpa only [hread, exteriorPower.oneEquiv_ιMulti, map_zero] using bad
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg ULift.down bad')
end ExteriorKernelTests

namespace ExteriorDeletionTests
private abbrev R := ZMod 2
private abbrev V := Fin 2 → R
private def e (i : Fin 2) : V := Pi.single i 1
private def read : (⋀[R]^1 V) ⊗[R] V →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map
      ((LinearMap.proj 0 : V →ₗ[R] R).comp (exteriorPower.oneEquiv R V).toLinearMap)
      (LinearMap.proj 1 : V →ₗ[R] R))
example :
    Function.Injective (exteriorPower.deletion R V 1) ∧
      read (exteriorPower.deletion R V 1
        (exteriorPower.ιMulti R 2 ![e 0, e 1])) = 1 := by
  refine ⟨exteriorPower.deletion_injective R V 1, ?_⟩
  have h0 : (![e 0, e 1] : Fin 2 → V) ∘ (0 : Fin 2).succAbove =
      fun _ : Fin 1 => e 1 := by funext i; fin_cases i; rfl
  have h1 : (![e 0, e 1] : Fin 2 → V) ∘ (1 : Fin 2).succAbove =
      fun _ : Fin 1 => e 0 := by funext i; fin_cases i; rfl
  rw [exteriorPower.deletion_apply_ιMulti, Fin.sum_univ_two, h0, h1]
  have hs : (-1 : R) = 1 := by decide
  simp only [hs, one_pow, one_smul]
  simp [read, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    exteriorPower.oneEquiv_ιMulti, e]
end ExteriorDeletionTests

namespace ExteriorBalancedTests
private abbrev R := ZMod 4
private def read : R ⊗[ℤ] (⋀[ℤ]^1 ℤ) →ₗ[ℤ] R :=
  (TensorProduct.rid ℤ R).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R)
      (exteriorPower.oneEquiv ℤ ℤ).toLinearMap)
private lemma read_one_word (a : R) :
    read (a ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => (1 : ℤ))) = a := by
  change (TensorProduct.rid ℤ R).toLinearMap
    ((TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R)
      (exteriorPower.oneEquiv ℤ ℤ).toLinearMap)
        (a ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => (1 : ℤ)))) = a
  rw [TensorProduct.map_tmul]
  simp only [LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.oneEquiv_ιMulti, TensorProduct.rid_tmul, one_smul]

example :
    letI : Module ℤ (⋀[R]^1 (R ⊗[ℤ] ℤ)) := Module.compHom _ (algebraMap ℤ R)
    read (exteriorPower.balancedBaseChangeEquiv ℤ R R ℤ 1
      (TensorProduct.Balanced.mk ℤ R R (⋀[R]^1 (R ⊗[ℤ] ℤ)) (2 : R)
        ((3 : R) • exteriorPower.ιMulti R 1
          (fun _ : Fin 1 => (1 : R) ⊗ₜ[ℤ] (1 : ℤ))))) = 2 ∧ (2 : R) ≠ 0 := by
  let : Module ℤ (⋀[R]^1 (R ⊗[ℤ] ℤ)) := Module.compHom _ (algebraMap ℤ R)
  constructor
  · rw [exteriorPower.balancedBaseChangeEquiv_mk_smul_ιMulti]
    rw [read_one_word, MulOpposite.smul_eq_mul_unop]
    decide
  · decide

private def double : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

private lemma double_one : double 1 = 2 := by
  simp [double]

private lemma read_word (a : R) (b : ℤ) :
    read (a ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => b)) = b • a := by
  change (TensorProduct.rid ℤ R).toLinearMap
    ((TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R)
      (exteriorPower.oneEquiv ℤ ℤ).toLinearMap)
        (a ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ : Fin 1 => b))) = b • a
  rw [TensorProduct.map_tmul]
  simp only [LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.oneEquiv_ιMulti, TensorProduct.rid_tmul]

example :
    letI : Module ℤ (⋀[R]^1 (R ⊗[ℤ] ℤ)) := Module.compHom _ (algebraMap ℤ R)
    let x := TensorProduct.Balanced.mk ℤ R R (⋀[R]^1 (R ⊗[ℤ] ℤ)) (1 : R)
      (exteriorPower.ιMulti R 1 (fun _ : Fin 1 => (1 : R) ⊗ₜ[ℤ] (1 : ℤ)))
    let E := exteriorPower.balancedBaseChangeEquiv ℤ R R ℤ 1
    let B := exteriorPower.balancedBaseChangeMap ℤ R R ℤ double 1
    let G := TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R) (exteriorPower.map 1 double)
    read (E (B x)) = (2 : R) ∧ read (G (E x)) = (2 : R) ∧
      E (B x) = G (E x) ∧ B x ≠ 0 ∧ B x ≠ x := by
  let : Module ℤ (⋀[R]^1 (R ⊗[ℤ] ℤ)) := Module.compHom _ (algebraMap ℤ R)
  let x := TensorProduct.Balanced.mk ℤ R R (⋀[R]^1 (R ⊗[ℤ] ℤ)) (1 : R)
    (exteriorPower.ιMulti R 1 (fun _ : Fin 1 => (1 : R) ⊗ₜ[ℤ] (1 : ℤ)))
  let E := exteriorPower.balancedBaseChangeEquiv ℤ R R ℤ 1
  let B := exteriorPower.balancedBaseChangeMap ℤ R R ℤ double 1
  let G := TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R) (exteriorPower.map 1 double)
  change read (E (B x)) = (2 : R) ∧ read (G (E x)) = (2 : R) ∧
    E (B x) = G (E x) ∧ B x ≠ 0 ∧ B x ≠ x
  have hx : read (E x) = (1 : R) := by
    dsimp only [E, x]
    rw [exteriorPower.balancedBaseChangeEquiv_mk_ιMulti, read_one_word]
  have hleft : read (E (B x)) = (2 : R) := by
    dsimp only [E, B, x]
    rw [exteriorPower.balancedBaseChangeMap_mk_ιMulti,
      exteriorPower.balancedBaseChangeEquiv_mk_ιMulti]
    have hword : (fun _ : Fin 1 => double 1) = fun _ : Fin 1 => (2 : ℤ) := by
      funext i
      exact double_one
    rw [hword, read_word]
    decide
  have hsquare : E (B x) = G (E x) :=
    LinearMap.congr_fun
      (exteriorPower.balancedBaseChangeEquiv_naturality ℤ R R ℤ double 1) x
  have hright : read (G (E x)) = (2 : R) := (congrArg read hsquare).symm.trans hleft
  refine ⟨hleft, hright, hsquare, ?_, ?_⟩
  · intro h
    have bad := congrArg (fun y => read (E y)) h
    have bad' : (2 : R) = 0 := by simpa only [hleft, map_zero] using bad
    exact (by decide : (2 : R) ≠ 0) bad'
  · intro h
    have bad := congrArg (fun y => read (E y)) h
    rw [hleft, hx] at bad
    exact (by decide : (2 : R) ≠ 1) bad
end ExteriorBalancedTests
