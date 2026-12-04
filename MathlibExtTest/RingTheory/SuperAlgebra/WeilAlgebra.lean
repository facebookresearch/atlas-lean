/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilAlgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.NormNum

noncomputable section

namespace MathlibExtTest.SuperWeil

abbrev D := TrivSqZeroExt ℚ ℚ

def augmentation : D →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ ℚ

@[simp]
lemma augmentation_apply (x : D) : augmentation x = x.fst := rfl

local instance : Module.Finite ℚ D := by
  change Module.Finite ℚ (ℚ × ℚ)
  infer_instance

lemma kernel_product (x : Fin 2 → D) (hx : ∀ i, augmentation (x i) = 0) :
    (List.ofFn x).prod = 0 := by
  have h0 : (x 0).fst = 0 := by simpa using hx 0
  have h1 : (x 1).fst = 0 := by simpa using hx 1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h0, h1]

def coefficients : SuperWeilAlgebra ℚ D where
  super := SuperCommAlgebra.ofCommRing ℚ D
  augmentation := augmentation
  augmentation_parity _ := rfl
  moduleFinite := inferInstance
  order := 1
  kernel_products := kernel_product

example : coefficients.order = 1 := rfl

example : augmentation (TrivSqZeroExt.inr (1 : ℚ)) = 0 := by simp

example : TrivSqZeroExt.inr (1 : ℚ) ≠ (0 : D) := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  norm_num at h'

example : (TrivSqZeroExt.inr (1 : ℚ) : D) ^ (coefficients.order + 1) = 0 :=
  coefficients.pow_eq_zero (by simp [coefficients])

example : IsNilpotent (TrivSqZeroExt.inr (1 : ℚ) : D) :=
  coefficients.nilpotent_ker _ (by simp [coefficients])

example : augmentation.augmentationIdealFiltration 0 = ⊤ :=
  augmentation.augmentationIdealFiltration_zero

example : augmentation.augmentationIdealFiltration 1 =
    LinearMap.ker augmentation.toLinearMap ^ 1 :=
  augmentation.augmentationIdealFiltration_eq_kernel_pow one_ne_zero

example : augmentation.augmentationIdealFiltration 1 *
    augmentation.augmentationIdealFiltration 1 ≤ augmentation.augmentationIdealFiltration 2 :=
  augmentation.augmentationIdealFiltration_mul_le 1 1

example : (RingHom.ker augmentation.toRingHom) ^ 2 = ⊥ :=
  augmentation.augmentationIdeal_pow_eq_bot 1 kernel_product

example : augmentation.augmentationIdealFiltration 2 = ⊥ :=
  coefficients.filtration_eq_bot (by decide)

example : LinearMap.ker augmentation.toLinearMap ^ 2 = ⊥ :=
  (Submodule.pow_eq_bot_iff_ordered_products _ 2).mpr
    (fun x hx ↦ kernel_product x (fun i ↦ LinearMap.mem_ker.mp (hx i)))

example (f : D →ₐ[ℚ] ℚ) : f = (Algebra.ofId ℚ ℚ).comp augmentation :=
  augmentation.eq_scalarAugmentation_of_nilpotent_ker
    (fun x hx ↦ coefficients.nilpotent_ker x hx) f

-- This consumer does not assume a field, finiteness or a parity structure.
example {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] [IsReduced B] (ε : A →ₐ[R] R)
    (h : ∀ x, ε x = 0 → IsNilpotent x) (f : A →ₐ[R] B) :
    f = (Algebra.ofId R B).comp ε := ε.eq_scalarAugmentation_of_nilpotent_ker h f

end MathlibExtTest.SuperWeil
