/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFiniteSpan
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Faithfully flat descent of the finite-span evaluation range

Finite spanning of the values of a function is preserved and reflected by faithfully
flat pointwise scalar extension. A finite generating family of tensors is supported
in the base change of one finitely generated submodule of the original module. The
faithfully flat unit on the quotient by that submodule detects membership in it.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TensorProduct

variable {R X M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : Type*) [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]

/-- The values of a function lie in one finitely generated submodule if and only if its
pointwise scalar extension has this property over the faithfully flat algebra. -/
theorem exists_fg_range_subset_iff_one_tmul (f : X → M) :
    (∃ P : Submodule R M, P.FG ∧ Set.range f ⊆ (P : Set M)) ↔
      ∃ Q : Submodule B (B ⊗[R] M), Q.FG ∧
        Set.range (fun x ↦ (1 : B) ⊗ₜ[R] f x) ⊆ (Q : Set (B ⊗[R] M)) := by
  constructor
  · rintro ⟨P, ⟨g, hg⟩, hf⟩
    refine ⟨P.baseChange B, ?_, ?_⟩
    · rw [← hg, Submodule.baseChange_span]
      exact Submodule.fg_span (g.finite_toSet.image _)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.tmul_mem_baseChange_of_mem 1 (hf ⟨x, rfl⟩)
  · rintro ⟨Q, ⟨g, hg⟩, hf⟩
    obtain ⟨P, hP, hgen⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
      (g : Set (B ⊗[R] M)) g.finite_toSet
    have hle : Q ≤ P.baseChange B := by
      rw [← hg, Submodule.span_le]
      intro w hw
      obtain ⟨v, hv⟩ := hgen hw
      refine ⟨v, ?_⟩
      rw [LinearMap.baseChange_eq_lTensor]
      exact hv
    have hcomp : P.mkQ.comp P.subtype = 0 := by
      apply LinearMap.ext
      intro p
      exact (Submodule.Quotient.mk_eq_zero P).2 p.property
    refine ⟨P, Module.Finite.iff_fg.mp hP, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hle (hf ⟨x, rfl⟩)
    have hz' := congrArg (P.mkQ.baseChange B) hz
    have hzero : (1 : B) ⊗ₜ[R] P.mkQ (f x) = 0 := by
      rw [← LinearMap.baseChange_tmul, ← hz', ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_zero, LinearMap.zero_apply]
    rw [← P.ker_mkQ]
    apply LinearMap.mem_ker.mpr
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) (M ⧸ P)
    change (1 : B) ⊗ₜ[R] P.mkQ (f x) = (1 : B) ⊗ₜ[R] (0 : M ⧸ P)
    rw [tmul_zero]
    exact hzero

/-- Membership in the full-function tensor evaluation range is equivalent to membership
in the extended range for the pointwise scalar extension along a faithfully flat algebra. -/
theorem mem_range_piScalarRightHom_iff_baseChange (f : X → M) :
    f ∈ (piScalarRightHom R R M X).range ↔
      (fun x ↦ (1 : B) ⊗ₜ[R] f x) ∈ (piScalarRightHom B B (B ⊗[R] M) X).range := by
  rw [mem_range_piScalarRightHom_iff, mem_range_piScalarRightHom_iff]
  exact exists_fg_range_subset_iff_one_tmul B f

end TensorProduct
