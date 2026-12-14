/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackHom
import Mathlib.Algebra.Group.Prod

open GroupKnapsack

private def diagonal (G : Type*) [Group G] : G →* G × G where
  toFun g := (g, g)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem diagonal_injective (G : Type*) [Group G] :
    Function.Injective (diagonal G) :=
  fun _ _ h => congrArg Prod.fst h

-- Reflect a solution using exponent −1 through the diagonal embedding.
example {G : Type*} [Group G] (g : G) :
    IntSolvable (fun _ : Fin 1 => g) g⁻¹ := by
  apply (intSolvable_map_iff (diagonal G) (diagonal_injective G) _ _).mp
  refine ⟨fun _ => -1, ?_⟩
  simp [List.ofFn_succ]

-- Mapping changes constants and bases, not the repeated variable.
example {G H : Type*} [Group G] [Group H] (f : G →* H) (g h : G) :
    ExponentSystemSolvable
      [[.const (f g), .pow (f g⁻¹) (), .pow (f h) (), .const (f h⁻¹)]] := by
  have hs : ExponentSystemSolvable
      ([[.const g, .pow g⁻¹ (), .pow h (), .const h⁻¹]] :
        List (List (ExponentFactor G Unit))) := by
    refine ⟨fun _ => 1, ?_⟩
    intro equation heq
    simp only [List.mem_singleton] at heq
    subst equation
    simp [ExponentFactor.eval]
  exact hs.map f

private def collapse (G : Type*) [Group G] : G →* G where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

-- The converse fails for a noninjective homomorphism even with no bases.
example {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    NatSolvable (n := 0) (fun _ => (1 : G)) (collapse G g) ∧
      ¬ NatSolvable (n := 0) (fun _ => (1 : G)) g := by
  constructor
  · exact ⟨fun _ => 0, rfl⟩
  · rintro ⟨x, hx⟩
    exact hg (by simpa only [List.ofFn_zero, List.prod_nil] using hx.symm)
