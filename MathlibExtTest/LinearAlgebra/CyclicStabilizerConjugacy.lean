/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CyclicStabilizerConjugacy
import Mathlib.LinearAlgebra.Prod

namespace Module.End.CyclicStabilizerTests

open Polynomial LinearMap

private abbrev V := ℚ × ℚ
private def A : End ℚ V := (LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)
private def B : End ℚ V := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)
private def U : Submodule ℚ V := (LinearMap.snd ℚ ℚ ℚ).ker

private theorem invA : U ≤ U.comap A := fun _ _ => rfl
private theorem invB : U ≤ U.comap B := fun _ hx => hx

private theorem cycA : ∃ v : V, Function.Surjective (fun p : ℚ[X] => aeval A p v) := by
  refine ⟨(1,1), fun x => ⟨C (x.1 - x.2) * X + C x.2, ?_⟩⟩
  simp only [map_add, map_mul, aeval_C, aeval_X]
  ext <;> simp [A]

private theorem cycB : ∃ v : V, Function.Surjective (fun p : ℚ[X] => aeval B p v) := by
  refine ⟨(1,1), fun x => ⟨C (x.2 - x.1) * X + C x.1, ?_⟩⟩
  simp only [map_add, map_mul, aeval_C, aeval_X]
  ext <;> simp [B]

-- Swapping the two axes conjugates the projections. A conjugator preserving the first axis
-- cannot do so: the restricted minimal polynomials are X−1 and X.
example : (∃ e : V ≃ₗ[ℚ] V, e.conj A = B) ∧
    ¬ ∃ e : V ≃ₗ[ℚ] V, U.map e.toLinearMap = U ∧ e.conj A = B := by
  refine ⟨⟨LinearEquiv.prodComm ℚ ℚ ℚ, LinearMap.ext fun _ => rfl⟩, fun h => ?_⟩
  let u : U := ⟨(1,0), rfl⟩
  have hu : u ≠ 0 := fun he => one_ne_zero (congrArg (fun z : U => z.val.1) he)
  let _ : Nontrivial U := ⟨u, 0, hu⟩
  have h₁ : A.restrict invA = (1 : End ℚ U) := by
    apply LinearMap.ext; intro x; apply Subtype.ext; exact Prod.ext rfl x.prop.symm
  have h₂ : B.restrict invB = (0 : End ℚ U) := by
    apply LinearMap.ext; intro x; apply Subtype.ext; exact Prod.ext rfl x.prop
  have hm := ((exists_conjugacy_stabilizing_iff_minpoly A B U invA invB cycA cycB).mp h).2
  rw [h₁, h₂, minpoly.one, minpoly.zero] at hm
  simpa using congrArg (fun p : ℚ[X] => p.coeff 0) hm

-- With no subspace constraint beyond preserving zero, the ambient polynomial suffices.
example {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (S T : End K E) (hS : ∃ v : E, Function.Surjective (fun p : K[X] => aeval S p v))
    (hT : ∃ w : E, Function.Surjective (fun p : K[X] => aeval T p w))
    (h : minpoly K S = minpoly K T) :
    ∃ e : E ≃ₗ[K] E, (⊥ : Submodule K E).map e.toLinearMap = ⊥ ∧ e.conj S = T := by
  apply (exists_conjugacy_stabilizing_iff_minpoly S T ⊥ bot_le bot_le hS hT).mpr
  exact ⟨h, congrArg (minpoly K) (Subsingleton.elim _ _)⟩

end Module.End.CyclicStabilizerTests
