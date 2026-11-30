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
# Joint coefficient naturality of Lie tensor quotients

Two coefficient maps preserving the original submodules induce maps on the native quotient
tensors. Their tensor map preserves the actual relation submodules because the quotient
projections commute with coefficient change. The tensor quotient equivalences and their
inverses satisfy the resulting squares. No relation-preservation or comparison-square
certificate is an additional input.
-/

@[expose] public section
noncomputable section

universe u v w w' w'' w3

open scoped TensorProduct

namespace TensorProduct.LieModule

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  {P : Type w''} [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
  {Q : Type w3} [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]

/-- Native tensor quotient projections commute with both original coefficient maps. -/
theorem quotientProjection_naturality (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    (quotientProjection S' T').comp (map g h) =
      (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)).comp
        (quotientProjection S T) := by
  apply LieModuleHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Preservation of both factor submodules implies preservation of the actual tensor relations. -/
theorem quotientRelations_le_comap (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    quotientRelations S T ≤ (quotientRelations S' T').comap (map g h) := by
  intro x hx
  have hx0 : x ∈ (quotientProjection S T).ker := by
    rw [quotientProjection_ker]
    exact hx
  change quotientProjection S T x = 0 at hx0
  have H := LieModuleHom.congr_fun (quotientProjection_naturality g h S T S' T' hg hh) x
  change quotientProjection S' T' (map g h x) =
    map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)
      (quotientProjection S T x) at H
  rw [hx0, map_zero] at H
  have hx' : map g h x ∈ (quotientProjection S' T').ker := H
  rw [quotientProjection_ker] at hx'
  exact hx'

/-- The Lie tensor quotient equivalence is natural in both coefficient maps on actual carriers. -/
theorem quotientTensorEquiv_naturality (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    (LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
      (quotientRelations_le_comap g h S T S' T' hg hh)).comp
        (quotientTensorEquiv S T).toLieModuleHom =
      (quotientTensorEquiv S' T').toLieModuleHom.comp
        (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)) := by
  apply LieModuleHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul qm qn =>
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' S qm
    obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' T qn
    change (LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
        (quotientRelations_le_comap g h S T S' T' hg hh))
        (quotientTensorEquiv S T
          (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n)) =
      quotientTensorEquiv S' T'
        (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)
          (LieSubmodule.Quotient.mk' S m ⊗ₜ[R] LieSubmodule.Quotient.mk' T n))
    simp only [quotientTensorEquiv_tmul_mk, LieSubmodule.mapQ_mk, map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The inverse Lie tensor quotient comparisons satisfy the same joint coefficient square. -/
theorem quotientTensorEquiv_symm_naturality (g : M →ₗ⁅R,L⁆ P) (h : N →ₗ⁅R,L⁆ Q)
    (S : LieSubmodule R L M) (T : LieSubmodule R L N)
    (S' : LieSubmodule R L P) (T' : LieSubmodule R L Q)
    (hg : S ≤ S'.comap g) (hh : T ≤ T'.comap h) :
    (quotientTensorEquiv S' T').symm.toLieModuleHom.comp
        (LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
          (quotientRelations_le_comap g h S T S' T' hg hh)) =
      (map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)).comp
        (quotientTensorEquiv S T).symm.toLieModuleHom := by
  let F := map (LieSubmodule.mapQ S S' g hg) (LieSubmodule.mapQ T T' h hh)
  let G := LieSubmodule.mapQ (quotientRelations S T) (quotientRelations S' T') (map g h)
    (quotientRelations_le_comap g h S T S' T' hg hh)
  apply LieModuleHom.ext
  intro x
  change (quotientTensorEquiv S' T').symm (G x) = F ((quotientTensorEquiv S T).symm x)
  apply (quotientTensorEquiv S' T').symm_apply_eq.mpr
  have hv := LieModuleHom.congr_fun (quotientTensorEquiv_naturality g h S T S' T' hg hh)
    ((quotientTensorEquiv S T).symm x)
  change G (quotientTensorEquiv S T ((quotientTensorEquiv S T).symm x)) =
    quotientTensorEquiv S' T' (F ((quotientTensorEquiv S T).symm x)) at hv
  simpa only [(quotientTensorEquiv S T).apply_symm_apply x] using hv

end TensorProduct.LieModule
