/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectiveIntersections
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.NormNum

/-!
# Intersections over the first projection of a product ring

The coefficient algebra is `ℚ` over `ℚ × ℚ` by first projection. The scalar
subalgebra at index `i` imposes equality between values at `0` and `i`. A constant
tensor lies in all the images, whereas a spike at `7` fails the seventh constraint.
-/

open scoped TensorProduct

noncomputable section

namespace FiniteProjectiveIntersectionsTest

private abbrev R := ℚ × ℚ
private abbrev A := ℕ → R

local instance : Algebra R ℚ := (RingHom.fst ℚ ℚ).toAlgebra

private def sectionMap : ℚ →ₗ[R] R where
  toFun x := (x, 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' r _ := Prod.ext rfl (mul_zero r.2).symm

private abbrev projection : R →ₗ[R] ℚ := Algebra.linearMap R ℚ

private theorem split : projection.comp sectionMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rfl

local instance : Module.Projective R ℚ := Module.Projective.of_split sectionMap projection split
local instance : Module.Finite R ℚ :=
  Module.Finite.of_surjective projection fun x ↦ ⟨sectionMap x, LinearMap.congr_fun split x⟩

example : ¬ Module.Free R ℚ := by
  intro h
  let _ := h
  have he : ((0, 1) : R) = 0 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℚ)
    intro x
    rfl
  exact one_ne_zero (congrArg (fun r : R ↦ r.2) he)

private def constraint (i : ℕ) : Subalgebra R A where
  carrier := {s | s 0 = s i}
  mul_mem' hs ht := by rw [Set.mem_ofPred_eq, Pi.mul_apply, Pi.mul_apply, hs, ht]
  add_mem' hs ht := by rw [Set.mem_ofPred_eq, Pi.add_apply, Pi.add_apply, hs, ht]
  algebraMap_mem' _ := rfl

private abbrev inclusion (S : Subalgebra R A) : ℚ ⊗[R] S →ₐ[ℚ] ℚ ⊗[R] A :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) S.val

private def readAt (i : ℕ) : ℚ ⊗[R] A →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.rid R ℚ ℚ).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (Pi.evalAlgHom R (fun _ : ℕ ↦ R) i))

private def shared : ℚ ⊗[R] A := (3 : ℚ) ⊗ₜ[R] (fun _ ↦ (2, 5))

example : (∀ i, shared ∈ (inclusion (constraint i)).range) ∧
    shared ∈ (inclusion (⨅ i, constraint i)).range ∧ readAt 7 shared = 6 := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · exact ⟨(3 : ℚ) ⊗ₜ[R] (⟨fun _ ↦ (2, 5), rfl⟩ : constraint i), rfl⟩
  · exact ⟨(3 : ℚ) ⊗ₜ[R] (⟨fun _ ↦ (2, 5), (Algebra.mem_iInf).mpr (fun _ ↦ rfl)⟩ :
      (⨅ i, constraint i : Subalgebra R A)), rfl⟩
  · change (2 : ℚ) * 3 = 6
    norm_num

private def spike : ℚ ⊗[R] A := (1 : ℚ) ⊗ₜ[R] (fun i ↦ if i = 7 then (1, 0) else 0)

private theorem image_agrees (i : ℕ) (z : ℚ ⊗[R] constraint i) :
    readAt 0 (inclusion (constraint i) z) = readAt i (inclusion (constraint i) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b s =>
    change s.val 0 • b = s.val i • b
    exact congrArg (fun r : R ↦ r • b) s.property
  | add z w hz hw => simp only [map_add, hz, hw]

example : readAt 0 spike = 0 ∧ readAt 7 spike = 1 ∧
    spike ∉ (inclusion (constraint 7)).range := by
  have h0 : readAt 0 spike = 0 := by
    change ((0 : R).1 : ℚ) * 1 = 0
    exact zero_mul _
  have h7 : readAt 7 spike = 1 := by
    change (1 : ℚ) * 1 = 1
    exact one_mul _
  refine ⟨h0, h7, ?_⟩
  rintro ⟨z, hz⟩
  have he := image_agrees 7 z
  change inclusion (constraint 7) z = spike at hz
  rw [hz, h0, h7] at he
  exact zero_ne_one he

example : (inclusion (⨅ i, constraint i)).range = ⨅ i, (inclusion (constraint i)).range :=
  Subalgebra.range_tensorProduct_map_iInf constraint

example (S : Empty → Subalgebra R A) : (inclusion (⨅ i, S i)).range = ⊤ := by
  rw [Subalgebra.range_tensorProduct_map_iInf]
  exact eq_top_iff.mpr fun _ _ ↦ (Algebra.mem_iInf).mpr fun i ↦ i.elim

end FiniteProjectiveIntersectionsTest
