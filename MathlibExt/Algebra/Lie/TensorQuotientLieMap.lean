/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Lie.TensorQuotient

/-!
# Tensor quotient comparison across different Lie coefficient actions

Ground-linear factor maps preserving the original submodules preserve the actual tensor
relation submodules, even when the source and target Lie actions differ. The native quotient
tensor equivalences satisfy forward and inverse ground-linear squares on their actual
carriers. Enveloping compatibility can then use a Lie homomorphism and its original factor
intertwiners, without assuming a resulting quotient square.
-/

@[expose] public section
noncomputable section

universe u v v' w w' w'' w3

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R : Type u} [CommRing R]
  {L : Type v} [LieRing L] [LieAlgebra R L]
  {L' : Type v'} [LieRing L'] [LieAlgebra R L']
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L' P] [LieModule R L' P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L' Q] [LieModule R L' Q]

/-- Original submodule-preserving factor maps preserve the actual linear tensor relations. -/
theorem quotientRelations_le_comap_linear (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hg : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hh : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    (quotientRelations S T).toSubmodule ≤
      (quotientRelations S' T').toSubmodule.comap (TensorProduct.map g h) := by
  let K : Submodule R (P ⊗[R] Q) :=
    LinearMap.range (TensorProduct.map S'.toSubmodule.subtype (LinearMap.id : Q →ₗ[R] Q)) ⊔
      LinearMap.range (TensorProduct.map (LinearMap.id : P →ₗ[R] P) T'.toSubmodule.subtype)
  change LinearMap.range (TensorProduct.map S.toSubmodule.subtype LinearMap.id) ⊔
    LinearMap.range (TensorProduct.map LinearMap.id T.toSubmodule.subtype) ≤
      K.comap (TensorProduct.map g h)
  apply sup_le
  · intro x hx
    obtain ⟨s, rfl⟩ := hx
    change TensorProduct.map g h (TensorProduct.map S.toSubmodule.subtype LinearMap.id s) ∈ K
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      change g (m : M) ⊗ₜ[R] h n ∈ K
      exact le_sup_left ⟨(⟨g m, hg m.property⟩ : S'.toSubmodule) ⊗ₜ[R] h n, rfl⟩
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  · intro x hx
    obtain ⟨s, rfl⟩ := hx
    change TensorProduct.map g h (TensorProduct.map LinearMap.id T.toSubmodule.subtype s) ∈ K
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      change g m ⊗ₜ[R] h (n : N) ∈ K
      exact le_sup_right ⟨g m ⊗ₜ[R] (⟨h n, hh n.property⟩ : T'.toSubmodule), rfl⟩
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy

/-- Tensor quotient equivalences commute with raw factor maps across distinct Lie actions. -/
theorem quotientTensorEquiv_linear_naturality (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hg : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hh : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    (Submodule.mapQ (quotientRelations S T).toSubmodule
      (quotientRelations S' T').toSubmodule (TensorProduct.map g h)
        (quotientRelations_le_comap_linear g h S T S' T' hg hh)).comp
          (quotientTensorEquiv S T).toLinearEquiv.toLinearMap =
      (quotientTensorEquiv S' T').toLinearEquiv.toLinearMap.comp
        (TensorProduct.map (Submodule.mapQ S.toSubmodule S'.toSubmodule g hg)
          (Submodule.mapQ T.toSubmodule T'.toSubmodule h hh)) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    change LieSubmodule.Quotient.mk' (quotientRelations S' T') (g m ⊗ₜ[R] h n) =
      LieSubmodule.Quotient.mk' (quotientRelations S' T') (g m ⊗ₜ[R] h n)
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The inverse quotient tensor comparisons satisfy the same ground-linear coefficient square. -/
theorem quotientTensorEquiv_symm_linear_naturality (g : M →ₗ[R] P) (h : N →ₗ[R] Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L' P) (T' : LieSubmodule R L' Q)
    (hg : S.toSubmodule ≤ S'.toSubmodule.comap g)
    (hh : T.toSubmodule ≤ T'.toSubmodule.comap h) :
    (quotientTensorEquiv S' T').symm.toLinearEquiv.toLinearMap.comp
        (Submodule.mapQ (quotientRelations S T).toSubmodule
          (quotientRelations S' T').toSubmodule (TensorProduct.map g h)
            (quotientRelations_le_comap_linear g h S T S' T' hg hh)) =
      (TensorProduct.map (Submodule.mapQ S.toSubmodule S'.toSubmodule g hg)
        (Submodule.mapQ T.toSubmodule T'.toSubmodule h hh)).comp
          (quotientTensorEquiv S T).symm.toLinearEquiv.toLinearMap := by
  let F := TensorProduct.map (Submodule.mapQ S.toSubmodule S'.toSubmodule g hg)
    (Submodule.mapQ T.toSubmodule T'.toSubmodule h hh)
  let G := Submodule.mapQ (quotientRelations S T).toSubmodule
    (quotientRelations S' T').toSubmodule (TensorProduct.map g h)
      (quotientRelations_le_comap_linear g h S T S' T' hg hh)
  apply LinearMap.ext
  intro x
  change (quotientTensorEquiv S' T').symm (G x) = F ((quotientTensorEquiv S T).symm x)
  apply (quotientTensorEquiv S' T').symm_apply_eq.mpr
  have hv := LinearMap.congr_fun (quotientTensorEquiv_linear_naturality g h S T S' T' hg hh)
    ((quotientTensorEquiv S T).symm x)
  change G (quotientTensorEquiv S T ((quotientTensorEquiv S T).symm x)) =
    quotientTensorEquiv S' T' (F ((quotientTensorEquiv S T).symm x)) at hv
  simpa only [(quotientTensorEquiv S T).apply_symm_apply x] using hv

end TensorProduct.LieModule
