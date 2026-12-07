/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.TensorProductUniformSupport
import Mathlib.Data.Fintype.EquivFin

/-!
# Surjectivity of the tensor-to-product comparison

Only factors with nontrivial underlying modules can contribute to the union of basis
supports. If both the basis label type and the set of nontrivial factors are infinite,
distinct active factors can prescribe distinct basis coordinates.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {R ι κ U : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]

/-- For a specified basis on the left, the native tensor-to-product map is surjective exactly
when the basis label type is finite or only finitely many factors have nontrivial modules. -/
theorem surjective_piRightHom_iff_finite_basis_or_finite_nontrivial_factors
    (b : Module.Basis κ R U) (N : ι → Type*) [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] :
    Function.Surjective (piRightHom R R U N) ↔
      Finite κ ∨ {i : ι | Nontrivial (N i)}.Finite := by
  classical
  constructor
  · intro hs
    by_contra! h
    let active : Set ι := {i | Nontrivial (N i)}
    let _ : Infinite κ := h.1
    let _ : Infinite active := Set.infinite_coe_iff.mpr h.2
    let a := Infinite.natEmbedding active
    let e := Infinite.natEmbedding κ
    let f (n : ℕ) : ι := (a n).val
    have hf : Function.Injective f := fun _ _ he ↦ a.injective (Subtype.ext he)
    have hnz (i : ι) (hi : Nontrivial (N i)) : ∃ x : N i, x ≠ 0 := by
      let _ := hi
      exact exists_ne 0
    let y (i : ι) : U ⊗[R] N i :=
      if hi : Nontrivial (N i) then
        b (e (Function.invFun f i)) ⊗ₜ[R] Classical.choose (hnz i hi)
      else 0
    obtain ⟨s, hsupport⟩ := (mem_range_piRightHom_iff_uniformSupport b N y).mp (hs y)
    have he (n : ℕ) : e n ∈ s := by
      have ha : Nontrivial (N (f n)) := (a n).property
      apply hsupport (f n)
      apply Finsupp.mem_support_iff.mpr
      have hy : y (f n) = b (e n) ⊗ₜ[R] Classical.choose (hnz (f n) ha) := by
        unfold y
        rw [dite_eq_left ha, Function.leftInverse_invFun hf n]
      rw [hy, equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, one_smul]
      exact Classical.choose_spec (hnz (f n) ha)
    exact (Set.infinite_range_of_injective e.injective) (s.finite_toSet.subset (by
      rintro _ ⟨n, rfl⟩
      exact he n))
  · intro h y
    apply (mem_range_piRightHom_iff_uniformSupport b N y).mpr
    rcases h with h | h
    · let _ := Fintype.ofFinite κ
      exact ⟨Finset.univ, fun _ _ _ ↦ Finset.mem_univ _⟩
    · let active : Finset ι := h.toFinset
      refine ⟨active.biUnion (fun i ↦ (equivFinsuppOfBasisLeft b (y i)).support), ?_⟩
      intro i j hj
      have hi : Nontrivial (N i) := by
        by_contra hn
        let _ : Subsingleton (N i) := not_nontrivial_iff_subsingleton.mp hn
        exact (Finsupp.mem_support_iff.mp hj) (Subsingleton.elim _ _)
      exact Finset.mem_biUnion.mpr ⟨i, h.mem_toFinset.mpr hi, hj⟩

end TensorProduct
