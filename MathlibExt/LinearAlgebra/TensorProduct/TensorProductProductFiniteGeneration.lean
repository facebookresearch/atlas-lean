/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite generation and surjectivity of tensor-to-product maps

A fixed list of generators of the left module gives a common expansion for every
component tensor. Conversely, a preimage of the family of all module elements,
viewed in tensors with the scalar ring, supplies a finite spanning set.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {R U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]

/-- If the left module is finitely generated, the native comparison to the product
of the tensors is surjective for every family of right modules. -/
theorem surjective_piRightHom_of_finite [Module.Finite R U] {I : Type*}
    (N : I → Type*) [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] :
    Function.Surjective (piRightHom R R U N) := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := U)
  have expand (i : I) (z : U ⊗[R] N i) :
      ∃ a : Fin n → N i, (∑ j, g j ⊗ₜ[R] a j) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have hu : u ∈ Submodule.span R (Set.range g) := by rw [hg]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hu
      refine ⟨fun j ↦ c j • v, ?_⟩
      simp only [← smul_tmul, ← sum_tmul, hc]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨fun j ↦ a j + b j, by simp only [tmul_add, Finset.sum_add_distrib, ha, hb]⟩
  intro y
  choose a ha using fun i ↦ expand i (y i)
  refine ⟨∑ j, g j ⊗ₜ[R] (fun i ↦ a i j), ?_⟩
  funext i
  simpa only [map_sum, Finset.sum_apply, piRightHom_tmul] using ha i

/-- It suffices to test surjectivity on the product of copies of the scalar ring indexed by
all elements of the left module. A preimage of `u ↦ (TensorProduct.rid R U).symm u`
supplies a finite generating set. -/
theorem finite_iff_surjective_piRightHom_self :
    Module.Finite R U ↔ Function.Surjective (piRightHom R R U (fun _ : U ↦ R)) := by
  constructor
  · intro h
    let _ := h
    exact surjective_piRightHom_of_finite (fun _ : U ↦ R)
  · intro h
    classical
    obtain ⟨z, hz⟩ := h (fun u ↦ (TensorProduct.rid R U).symm u)
    obtain ⟨s, rfl⟩ := exists_finset z
    let generators := s.image Prod.fst
    refine ⟨⟨generators, top_unique (fun u _ ↦ ?_)⟩⟩
    have hread := congrArg (fun y : U → U ⊗[R] R ↦ TensorProduct.rid R U (y u)) hz
    simp only [map_sum, Finset.sum_apply, piRightHom_tmul, rid_tmul,
      LinearEquiv.apply_symm_apply] at hread
    rw [← hread]
    exact Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hx))

end TensorProduct
