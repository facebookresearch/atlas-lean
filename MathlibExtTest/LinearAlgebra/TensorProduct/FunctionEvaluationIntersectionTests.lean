/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationIntersection
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Common tensor functions from incomparable subalgebras

One scalar algebra forgets the third Boolean coordinate and another forgets the second.
A function with values `1` and `ε` is represented using a different subdivision in each
algebra. In their intersection the two values are represented using only the first
coordinate.
-/

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationIntersectionTest

private abbrev X := Bool × Bool × Bool
private abbrev B := ℚ[ε]

private def fiberFunctions {Y : Type} (p : X → Y) : Subalgebra ℚ (X → ℚ) where
  carrier := { f | ∀ x y, p x = p y → f x = f y }
  mul_mem' hf hg x y h := by rw [Pi.mul_apply, Pi.mul_apply, hf x y h, hg x y h]
  add_mem' hf hg x y h := by rw [Pi.add_apply, Pi.add_apply, hf x y h, hg x y h]
  algebraMap_mem' _ _ _ _ := rfl

private def pullback {Y : Type} (p : X → Y) (f : Y → ℚ) : fiberFunctions p :=
  ⟨f ∘ p, fun _ _ h ↦ congrArg f h⟩

private def leftProjection (x : X) : Bool × Bool := (x.1, x.2.1)
private def rightProjection (x : X) : Bool × Bool := (x.1, x.2.2)
private abbrev S := fiberFunctions leftProjection
private abbrev T := fiberFunctions rightProjection

private theorem not_le_ST : ¬ S ≤ T := by
  intro h
  let f := pullback leftProjection (fun p ↦ if p.2 then 1 else 0)
  have hm : f.val ∈ T := h f.property
  have h01 : (0 : ℚ) = 1 := hm (false, false, false) (false, true, false) rfl
  exact zero_ne_one h01

private theorem not_le_TS : ¬ T ≤ S := by
  intro h
  let f := pullback rightProjection (fun p ↦ if p.2 then 1 else 0)
  have hm : f.val ∈ S := h f.property
  have h01 : (0 : ℚ) = 1 := hm (false, false, false) (false, false, true) rfl
  exact zero_ne_one h01

example : S ≠ ⊤ ∧ T ≠ ⊤ :=
  ⟨fun h ↦ not_le_TS (h.symm ▸ le_top), fun h ↦ not_le_ST (h.symm ▸ le_top)⟩

private def splitLeft (b : Bool) : S :=
  pullback leftProjection (fun p ↦ if p.1 = false ∧ p.2 = b then 1 else 0)

private def splitRight (c : Bool) : T :=
  pullback rightProjection (fun p ↦ if p.1 = true ∧ p.2 = c then 1 else 0)

private def leftInput : S ⊗[ℚ] B :=
  splitLeft false ⊗ₜ[ℚ] (1 : B) + splitLeft true ⊗ₜ[ℚ] (1 : B) +
    pullback leftProjection (fun p ↦ if p.1 then 1 else 0) ⊗ₜ[ℚ] (ε : B)

private def rightInput : T ⊗[ℚ] B :=
  pullback rightProjection (fun p ↦ if p.1 then 0 else 1) ⊗ₜ[ℚ] (1 : B) +
    splitRight false ⊗ₜ[ℚ] (ε : B) + splitRight true ⊗ₜ[ℚ] (ε : B)

private def firstIndicator (b : Bool) : (S ⊓ T : Subalgebra ℚ (X → ℚ)) :=
  ⟨fun x ↦ if x.1 = b then 1 else 0,
    ⟨fun _ _ h ↦ congrArg (fun p : Bool × Bool ↦ if p.1 = b then (1 : ℚ) else 0) h,
      fun _ _ h ↦ congrArg (fun p : Bool × Bool ↦ if p.1 = b then (1 : ℚ) else 0) h⟩⟩

private def commonInput : (S ⊓ T : Subalgebra ℚ (X → ℚ)) ⊗[ℚ] B :=
  firstIndicator false ⊗ₜ[ℚ] (1 : B) + firstIndicator true ⊗ₜ[ℚ] (ε : B)

private def expected (x : X) : B := if x.1 then ε else 1

private theorem left_readback : S.tensorEvalPi B leftInput = expected := by
  funext x
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;>
    simp [leftInput, splitLeft, pullback, leftProjection, expected]

private theorem right_readback : T.tensorEvalPi B rightInput = expected := by
  funext x
  rcases x with ⟨a, b, c⟩
  cases a <;> cases c <;>
    simp [rightInput, splitRight, pullback, rightProjection, expected]

private theorem common_readback : (S ⊓ T).tensorEvalPi B commonInput = expected := by
  funext x
  rcases x with ⟨a, b, c⟩
  cases a <;> simp [commonInput, firstIndicator, expected]

private def dualOfPair : (ℚ × ℚ) ≃ₗ[ℚ] B where
  toFun p := (p : TrivSqZeroExt ℚ ℚ)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def basis : Module.Basis (Fin 2) ℚ B := (Module.Basis.finTwoProd ℚ).map dualOfPair

local instance : Module.Free ℚ B := Module.Free.of_basis basis

example : ∃ z : (S ⊓ T : Subalgebra ℚ (X → ℚ)) ⊗[ℚ] B,
    (S ⊓ T).tensorEvalPi B z = S.tensorEvalPi B leftInput ∧
    (S ⊓ T).tensorEvalPi B z = T.tensorEvalPi B rightInput ∧ z = commonInput := by
  have h : expected ∈ ((S ⊓ T).tensorEvalPi B).range := by
    rw [Subalgebra.tensorEvalPi_range_inf S T (Subalgebra.tensorEvalPi_injective _ basis)]
    exact ⟨(AlgHom.mem_range _).mpr ⟨leftInput, left_readback⟩,
      (AlgHom.mem_range _).mpr ⟨rightInput, right_readback⟩⟩
  obtain ⟨z, hz⟩ := (AlgHom.mem_range _).mp h
  refine ⟨z, hz.trans left_readback.symm, hz.trans right_readback.symm, ?_⟩
  exact ((S ⊓ T).tensorEvalPi_injective basis) (hz.trans common_readback.symm)

example : ((S ⊓ T).tensorEvalPi B commonInput (false, true, true)).fst = 1 ∧
    ((S ⊓ T).tensorEvalPi B commonInput (true, false, true)).snd = 1 := by
  rw [common_readback]
  exact ⟨rfl, rfl⟩

end FunctionEvaluationIntersectionTest
