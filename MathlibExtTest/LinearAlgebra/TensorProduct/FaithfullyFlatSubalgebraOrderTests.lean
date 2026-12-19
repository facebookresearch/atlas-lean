/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatSubalgebraOrder
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.Basis

/-!
Over the faithfully flat polynomial algebra `ℚ[X]`, the coordinate projections
separate the tensor of `(1, 0)` from the scalar-extended diagonal subalgebra.
-/

open scoped TensorProduct

noncomputable section

namespace FaithfullyFlatSubalgebraOrderTests

private abbrev A := ℚ × ℚ
private abbrev B := Polynomial ℚ
private abbrev diagonal : Subalgebra ℚ A := ⊥
private abbrev whole : Subalgebra ℚ A := ⊤

private instance : Module.Free ℚ B := Module.Free.of_basis (Polynomial.basisMonomials ℚ)

example : Module.FaithfullyFlat ℚ B := inferInstance

private abbrev extend (U : Subalgebra ℚ A) : B ⊗[ℚ] U →ₐ[B] B ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) U.val

private def readCoord (f : A →ₐ[ℚ] ℚ) : B ⊗[ℚ] A →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℚ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) f)

private theorem readCoord_tmul (f : A →ₐ[ℚ] ℚ) (b : B) (a : A) :
    readCoord f (b ⊗ₜ[ℚ] a) = f a • b := by
  simp only [readCoord, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul]

private abbrev fst := AlgHom.fst ℚ ℚ ℚ
private abbrev snd := AlgHom.snd ℚ ℚ ℚ
private def witness : B ⊗[ℚ] A := (1 : B) ⊗ₜ[ℚ] ((1, 0) : A)

private theorem witness_coords : readCoord fst witness = 1 ∧ readCoord snd witness = 0 := by
  constructor
  · rw [witness, readCoord_tmul]
    change (1 : ℚ) • (1 : B) = 1
    exact one_smul _ _
  · rw [witness, readCoord_tmul]
    change (0 : ℚ) • (1 : B) = 0
    exact zero_smul _ _

example : witness ≠ 0 := by
  intro h
  have he := congrArg (readCoord fst) h
  rw [witness_coords.1, map_zero] at he
  exact one_ne_zero he

private theorem diagonal_coord (a : diagonal) : fst (a : A) = snd (a : A) := by
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp a.property
  rw [← hr]
  rfl

private theorem diagonal_tensor_coords (z : B ⊗[ℚ] diagonal) :
    readCoord fst (extend diagonal z) = readCoord snd (extend diagonal z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    simp only [extend, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, readCoord_tmul,
      Subalgebra.val_apply, diagonal_coord]
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem witness_not_diagonal : witness ∉ (extend diagonal).range := by
  rintro ⟨z, hz⟩
  change extend diagonal z = witness at hz
  have h := diagonal_tensor_coords z
  rw [hz, witness_coords.1, witness_coords.2] at h
  exact one_ne_zero h

private theorem witness_in_whole : witness ∈ (extend whole).range :=
  ⟨(1 : B) ⊗ₜ[ℚ] ⟨(1, 0), Algebra.mem_top⟩, rfl⟩

example : ¬ (extend whole).range ≤ (extend diagonal).range :=
  fun h ↦ witness_not_diagonal (h witness_in_whole)

example : (extend whole).range ≠ (extend diagonal).range :=
  fun h ↦ witness_not_diagonal (h ▸ witness_in_whole)

/-- The range inclusion is proper: the reverse inclusion would force the missing tensor
into the diagonal range. -/
example : (extend diagonal).range < (extend whole).range := by
  refine lt_of_le_not_ge
    ((Subalgebra.tensorProduct_range_le_iff_of_faithfullyFlat (B := B) diagonal whole).mpr
      bot_le) ?_
  exact fun h ↦ witness_not_diagonal (h witness_in_whole)

private def diagonalTwo : diagonal := ⟨(2, 2), Algebra.mem_bot.mpr ⟨(2 : ℚ), rfl⟩⟩

private def twoTensor : B ⊗[ℚ] diagonal := (1 : B) ⊗ₜ[ℚ] diagonalTwo

private theorem twoTensor_image : extend diagonal twoTensor = (1 : B) ⊗ₜ[ℚ] ((2, 2) : A) :=
  Algebra.TensorProduct.map_tmul (AlgHom.id B B) diagonal.val 1 diagonalTwo

/-- The proper diagonal has a literal preimage for `1 ⊗ₜ (2, 2)`, and both projections
of that actual image read `2`. -/
example : ∃ t : B ⊗[ℚ] diagonal, extend diagonal t = (1 : B) ⊗ₜ[ℚ] ((2, 2) : A) ∧
    readCoord fst (extend diagonal t) = 2 ∧ readCoord snd (extend diagonal t) = 2 := by
  refine ⟨twoTensor, twoTensor_image, ?_, ?_⟩
  all_goals
    rw [twoTensor_image, readCoord_tmul]
    change (2 : ℚ) • (1 : B) = 2
    rw [Algebra.smul_def, mul_one]
    exact Polynomial.C_ofNat 2

example : ((2, 2) : A) ∈ diagonal :=
  (Subalgebra.one_tmul_mem_tensorProduct_range_iff (B := B) diagonal (2, 2)).mp
    ⟨twoTensor, twoTensor_image⟩

private def tensorInclusion : B ⊗[ℚ] diagonal →ₐ[B] B ⊗[ℚ] whole :=
  Algebra.TensorProduct.map (AlgHom.id B B) (Subalgebra.inclusion (bot_le : diagonal ≤ whole))

private theorem extend_diagonal_factors :
    (extend whole).comp tensorInclusion = extend diagonal := by
  have hval : whole.val.comp (Subalgebra.inclusion (bot_le : diagonal ≤ whole)) = diagonal.val :=
    AlgHom.ext fun _ ↦ rfl
  unfold tensorInclusion
  change (Algebra.TensorProduct.map (AlgHom.id B B) whole.val).comp
    (Algebra.TensorProduct.map (AlgHom.id B B)
      (Subalgebra.inclusion (bot_le : diagonal ≤ whole))) = _
  rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hval]

/-- Factoring the native maps gives the extended range inclusion without using reflection. -/
private theorem diagonal_range_le : (extend diagonal).range ≤ (extend whole).range := by
  rintro x ⟨z, hz⟩
  change extend diagonal z = x at hz
  exact ⟨tensorInclusion z, (DFunLike.congr_fun extend_diagonal_factors z).trans hz⟩

example : diagonal ≤ whole :=
  (Subalgebra.tensorProduct_range_le_iff_of_faithfullyFlat (B := B) diagonal whole).mp
    diagonal_range_le

section Nonfaithful

private abbrev R₀ := ℚ × ℚ
private def A₀ := ℚ × (ℚ × ℚ)
private instance : CommRing A₀ := inferInstanceAs (CommRing (ℚ × (ℚ × ℚ)))
private abbrev project := RingHom.fst ℚ ℚ
private abbrev duplicate : R₀ →+* A₀ :=
  project.prod ((RingHom.snd ℚ ℚ).prod (RingHom.snd ℚ ℚ))

local instance : Algebra R₀ ℚ := project.toAlgebra
local instance : Algebra R₀ A₀ := duplicate.toAlgebra

private def splitFirst : ℚ →ₗ[R₀] R₀ where
  toFun r := (r, 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' r b := by
    change (r.1 * b, 0) = (r.1 * b, r.2 * 0)
    rw [mul_zero]

/-- Projection onto a factor is a module retract, hence flat. -/
example : Module.Flat R₀ ℚ := by
  apply Module.Flat.of_retract splitFirst (Algebra.linearMap R₀ ℚ)
  apply LinearMap.ext
  intro r
  rw [LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply]
  rfl

example : ¬ Module.FaithfullyFlat R₀ ℚ := by
  intro h
  let : Module.FaithfullyFlat R₀ ℚ := h
  have hz : algebraMap R₀ ℚ (0, 1) = algebraMap R₀ ℚ (0, 0) := rfl
  have he := congrArg Prod.snd ((FaithfulSMul.algebraMap_injective R₀ ℚ) hz)
  exact one_ne_zero he

private abbrev extendFirst (U : Subalgebra R₀ A₀) : ℚ ⊗[R₀] U →ₐ[ℚ] ℚ ⊗[R₀] A₀ :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) U.val

private def discarded : A₀ := (0, (1, 0))

/-- In the original algebra the discarded point distinguishes the two subalgebras. -/
example : discarded ∈ (⊤ : Subalgebra R₀ A₀) ∧ discarded ∉ (⊥ : Subalgebra R₀ A₀) := by
  refine ⟨Algebra.mem_top, ?_⟩
  intro h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp h
  have h₁ : r.2 = (1 : ℚ) := congrArg (fun a : A₀ ↦ a.2.1) hr
  have h₂ : r.2 = (0 : ℚ) := congrArg (fun a : A₀ ↦ a.2.2) hr
  exact one_ne_zero (h₁.symm.trans h₂)

private theorem discarded_tmul (b : ℚ) (a : A₀) (ha : a.1 = 0) : b ⊗ₜ[R₀] a = 0 := by
  let e : R₀ := (0, 1)
  have hfix : e • a = a := by
    change (0 * a.1, (1 * a.2.1, 1 * a.2.2)) = a
    exact Prod.ext ((zero_mul _).trans ha.symm) (Prod.ext (one_mul _) (one_mul _))
  have hkill : e • b = 0 := by change 0 * b = 0; exact zero_mul _
  rw [← hfix, ← TensorProduct.smul_tmul (R := R₀) e b a, hkill, TensorProduct.zero_tmul]

example : (1 : ℚ) ⊗ₜ[R₀] discarded = 0 := discarded_tmul 1 discarded rfl

private def projectAmbient : A₀ →ₐ[R₀] ℚ where
  toRingHom := RingHom.fst ℚ (ℚ × ℚ)
  commutes' _ := rfl

private def readFirst : ℚ ⊗[R₀] A₀ →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ ℚ) projectAmbient (fun _ _ ↦ Commute.all _ _)

private def retained : A₀ := (1, (0, 0))

/-- The same projected tensor algebra kills the second-factor direction but retains the first. -/
example : readFirst ((1 : ℚ) ⊗ₜ[R₀] discarded) = 0 ∧
    readFirst ((1 : ℚ) ⊗ₜ[R₀] retained) = 1 := by
  constructor
  · rw [readFirst, Algebra.TensorProduct.lift_tmul]
    change (1 : ℚ) * 0 = 0
    exact mul_zero _
  · rw [readFirst, Algebra.TensorProduct.lift_tmul]
    change (1 : ℚ) * 1 = 1
    exact one_mul _

/-- Every pure tensor comes from the scalar subalgebra after projecting the coefficients. -/
private theorem extendFirst_bot_range : (extendFirst ⊥).range = ⊤ := by
  apply top_unique
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    let c : (⊥ : Subalgebra R₀ A₀) :=
      ⟨algebraMap R₀ A₀ (a.1, 0), Algebra.mem_bot.mpr ⟨(a.1, 0), rfl⟩⟩
    refine ⟨b ⊗ₜ[R₀] c, ?_⟩
    change b ⊗ₜ[R₀] (c : A₀) = b ⊗ₜ[R₀] a
    have hz := discarded_tmul b (a - (c : A₀)) (sub_self a.1)
    rw [TensorProduct.tmul_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  | add z w hz hw => exact add_mem (hz Algebra.mem_top) (hw Algebra.mem_top)

example : (extendFirst ⊤).range = (extendFirst ⊥).range := by
  rw [extendFirst_bot_range]
  apply top_unique
  intro z _
  induction z using TensorProduct.inductionOn with
  | tmul b a => exact ⟨b ⊗ₜ[R₀] ⟨a, Algebra.mem_top⟩, rfl⟩
  | add z w hz hw => exact add_mem (hz Algebra.mem_top) (hw Algebra.mem_top)

end Nonfaithful

#print axioms Subalgebra.one_tmul_mem_tensorProduct_range_iff
#print axioms Subalgebra.tensorProduct_range_le_iff_of_faithfullyFlat
#print axioms Subalgebra.tensorProduct_range_eq_iff_of_faithfullyFlat

end FaithfullyFlatSubalgebraOrderTests
