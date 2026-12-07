/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationSigmaBlocks
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fintype.Option

/-!
# Indexed scalar block tests

The three point blocks are a singleton, Boolean pairs, and the empty type. The
Boolean-pair algebra only sees the first coordinate. The actual assembled tensor
has unequal nonzero values on the populated blocks. A function varying in the
second coordinate of the pair block fails the range condition only there.
-/

open scoped DualNumber TensorProduct

noncomputable section

namespace FunctionEvaluationSigmaBlocksTest

private abbrev I := Option Bool
private abbrev B := ℚ[ε]
private abbrev Pair := Bool × Bool

private def pairFunctions : Subalgebra ℚ (Pair → ℚ) where
  carrier := { f | ∀ x y : Pair, x.1 = y.1 → f x = f y }
  mul_mem' hf hg x y h := by rw [Pi.mul_apply, Pi.mul_apply, hf x y h, hg x y h]
  add_mem' hf hg x y h := by rw [Pi.add_apply, Pi.add_apply, hf x y h, hg x y h]
  algebraMap_mem' _ _ _ _ := rfl

private def X : I → Type
  | none => Empty
  | some false => Unit
  | some true => Pair

private def S : ∀ i, Subalgebra ℚ (X i → ℚ)
  | none => ⊤
  | some false => ⊤
  | some true => pairFunctions

private def mark (b : Bool) : S (some true) :=
  ⟨fun x ↦ if x.1 = b then 1 else 0,
    fun _ _ h ↦ congrArg (fun q : Bool ↦ if q = b then (1 : ℚ) else 0) h⟩

private def inputs : ∀ i, S i ⊗[ℚ] B
  | none => 0
  | some false => (1 : S (some false)) ⊗ₜ[ℚ] (2 : B)
  | some true => mark false ⊗ₜ[ℚ] ((3 : B) + ε) + mark true ⊗ₜ[ℚ] (ε : B)

private def extended (i : I) (s : S i) : Subalgebra.sigmaBlocks S :=
  (Subalgebra.sigmaBlocksEquiv S).symm (Pi.single i s)

private theorem extended_apply (i j : I) (s : S i) (x : X j) :
    (extended i s).val ⟨j, x⟩ = (Pi.single (M := fun k ↦ S k) i s j).val x := rfl

private abbrev split := Subalgebra.sigmaBlocksTensorEquiv S B
private def combined : Subalgebra.sigmaBlocks S ⊗[ℚ] B := split.symm inputs

private theorem assemble_slot (i : I) (s : S i) (b : B) :
    split.symm (Pi.single i (s ⊗ₜ[ℚ] b)) = extended i s ⊗ₜ[ℚ] b := by
  apply split.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  change Pi.single (M := fun k ↦ S k ⊗[ℚ] B) i (s ⊗ₜ[ℚ] b) j =
    (Pi.single (M := fun k ↦ S k) i s j) ⊗ₜ[ℚ] b
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne h, TensorProduct.zero_tmul]

private theorem combined_literal : combined =
    extended (some false) 1 ⊗ₜ[ℚ] (2 : B) +
      (extended (some true) (mark false) ⊗ₜ[ℚ] ((3 : B) + ε) +
        extended (some true) (mark true) ⊗ₜ[ℚ] (ε : B)) := by
  have h : inputs = Pi.single (some false) ((1 : S (some false)) ⊗ₜ[ℚ] (2 : B)) +
      (Pi.single (some true) (mark false ⊗ₜ[ℚ] ((3 : B) + ε)) +
        Pi.single (some true) (mark true ⊗ₜ[ℚ] (ε : B))) := by
    funext i
    rcases i with _ | (_ | _) <;> simp [inputs]
  rw [combined, h]
  simp only [map_add, assemble_slot]

-- These evaluations use the literal sum, not the split-evaluation or range theorem.
example : (Subalgebra.sigmaBlocks S).tensorEvalPi B combined ⟨some false, ()⟩ = (2 : B) ∧
    (Subalgebra.sigmaBlocks S).tensorEvalPi B combined ⟨some true, (false, true)⟩ = (3 : B) + ε ∧
    (Subalgebra.sigmaBlocks S).tensorEvalPi B combined ⟨some true, (true, false)⟩ = (ε : B) := by
  have readback (j : I) (x : X j) :
      (Subalgebra.sigmaBlocks S).tensorEvalPi B combined ⟨j, x⟩ =
        (Pi.single (M := fun k ↦ S k) (some false) 1 j).val x • (2 : B) +
          ((Pi.single (M := fun k ↦ S k) (some true) (mark false) j).val x • ((3 : B) + ε) +
            (Pi.single (M := fun k ↦ S k) (some true) (mark true) j).val x • (ε : B)) := by
    rw [combined_literal]
    simp only [Subalgebra.tensorEvalPi_apply, map_add, Subalgebra.tensorEval_tmul, extended_apply]
  refine ⟨(readback (some false) ()).trans ?_, (readback (some true) (false, true)).trans ?_,
    (readback (some true) (true, false)).trans ?_⟩
  all_goals simp [mark]
  · change (1 : ℚ) • (2 : B) + ((0 : ℚ) • (3 : B) + (0 : ℚ) • (ε : B) +
      (0 : ℚ) • (ε : B)) = 2
    simp
  · exact zero_smul ℚ (2 : B)
  · exact zero_smul ℚ (2 : B)

example (i : I) (x : X i) :
    (Subalgebra.sigmaBlocks S).tensorEvalPi B combined ⟨i, x⟩ =
      (S i).tensorEvalPi B (inputs i) x := by
  rw [Subalgebra.tensorEvalPi_sigmaBlocks_apply, combined, LinearEquiv.apply_symm_apply]

private def badPair (x : X (some true)) : B := if x.2 then 1 else 0

private theorem badPair_notMem : badPair ∉ ((S (some true)).tensorEvalPi B).range := by
  intro h
  obtain ⟨v, hv⟩ := (AlgHom.mem_range _).mp h
  have same (z : S (some true) ⊗[ℚ] B) :
      (S (some true)).tensorEvalPi B z (false, false) =
        (S (some true)).tensorEvalPi B z (false, true) := by
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      change s.val (false, false) • b = s.val (false, true) • b
      exact congrArg (fun r : ℚ ↦ r • b) (s.property (false, false) (false, true) rfl)
    | add u v hu hv =>
      change (S (some true)).tensorEval B (false, false) (u + v) =
        (S (some true)).tensorEval B (false, true) (u + v)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hu hv
  have hv' := same v
  rw [hv] at hv'
  exact zero_ne_one (show (0 : B) = 1 from hv')

private def restrictions : ∀ i, X i → B
  | some true => badPair
  | some false => (S (some false)).tensorEvalPi B (inputs (some false))
  | none => (S none).tensorEvalPi B (inputs none)

private def rejected (x : Σ i, X i) : B := restrictions x.1 x.2

example : (∀ i, i ≠ some true → restrictions i ∈ ((S i).tensorEvalPi B).range) ∧
    rejected ∉ ((Subalgebra.sigmaBlocks S).tensorEvalPi B).range := by
  refine ⟨?_, ?_⟩
  · rintro (_ | (_ | _)) h
    · exact AlgHom.mem_range_self _ _
    · exact AlgHom.mem_range_self _ _
    · exact (h rfl).elim
  · rw [Subalgebra.tensorEvalPi_sigmaBlocks_range]
    intro h
    exact badPair_notMem (h (some true) trivial)

end FunctionEvaluationSigmaBlocksTest
