/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NormalBasisSubgroupTrace

#print axioms IntermediateField.normal_basis_subgroup_trace_fixed_field

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

open Classical in
-- `H = ⊥`: the sum is `a` itself, fixed only by the identity, and it generates `L`.
example (a : L) (b : Module.Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g a) :
    (∀ g : L ≃ₐ[K] L, g a = a ↔ g = 1) ∧ K⟮a⟯ = ⊤ := by
  have h := normal_basis_subgroup_trace_fixed_field a b hb ⊥
  simp only [Fintype.sum_unique,
    show (default : (⊥ : Subgroup (L ≃ₐ[K] L))) = 1 from Subsingleton.elim _ _,
    OneMemClass.coe_one, AlgEquiv.one_apply, fixedField_bot, Subgroup.mem_bot] at h
  exact ⟨h.1, h.2.1⟩

open Classical in
-- `H = ⊤`: the full sum is fixed by every automorphism and generates only `K`.
example (a : L) (b : Module.Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g a) :
    (∀ g : L ≃ₐ[K] L, g (∑ h : (⊤ : Subgroup (L ≃ₐ[K] L)), h.val a) =
      ∑ h : (⊤ : Subgroup (L ≃ₐ[K] L)), h.val a) ∧
    K⟮∑ h : (⊤ : Subgroup (L ≃ₐ[K] L)), h.val a⟯ = ⊥ := by
  have h := normal_basis_subgroup_trace_fixed_field a b hb ⊤
  simp only [IsGalois.fixedField_top, Subgroup.mem_top, iff_true] at h
  exact ⟨h.1, h.2.1⟩

open Classical in
-- Normal `H`: the basis vector at a coset is `g x`, and it does not depend on the
-- representative `g` of the coset.
example (a : L) (b : Module.Basis (L ≃ₐ[K] L) K L) (hb : ∀ g, b g = g a)
    (H : Subgroup (L ≃ₐ[K] L)) [H.Normal] (g h : L ≃ₐ[K] L) (hh : h ∈ H) :
    (g * h) (∑ k : H, k.val a) = g (∑ k : H, k.val a) := by
  obtain ⟨B, hB⟩ := (normal_basis_subgroup_trace_fixed_field a b hb H).2.2 inferInstance
  rw [← hB, ← hB, QuotientGroup.mk_mul, QuotientGroup.eq_one_iff h |>.mpr hh, mul_one]
