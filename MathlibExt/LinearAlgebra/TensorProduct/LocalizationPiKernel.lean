/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.TypeStar

/-! # The kernel of tensoring a product with a localization

Every tensor with a localization as the left factor has a single fraction presentation.
The map to the product of the localized modules kills that fraction exactly when each
numerator coordinate has some annihilator in the submonoid. The fraction itself is zero
exactly when a single denominator annihilates the entire numerator family.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R ι : Type*} [CommRing R] (S : Submonoid R)
  (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Under the native module-localization equivalence, every tensor over a localization
has a single fraction presentation with its numerator in the product module. -/
theorem exists_localization_fraction (z : Localization S ⊗[R] (∀ i, M i)) :
    ∃ (x : ∀ i, M i) (s : S), Localization.mk 1 s ⊗ₜ[R] x = z := by
  let e := LocalizedModule.equivTensorProduct S (∀ i, M i)
  have h : ∃ (x : ∀ i, M i) (s : S), LocalizedModule.mk x s = e.symm z := by
    induction e.symm z using LocalizedModule.induction_on with
    | _ x s => exact ⟨x, s, rfl⟩
  obtain ⟨x, s, hs⟩ := h
  exact ⟨x, s, (LocalizedModule.equivTensorProduct_apply_mk S x s).symm.trans
    ((congrArg e hs).trans (e.apply_symm_apply z))⟩

private theorem fraction_tmul_eq_zero_iff {X : Type*} [AddCommGroup X] [Module R X]
    (x : X) (s : S) :
    Localization.mk 1 s ⊗ₜ[R] x = 0 ↔ ∃ t : S, t • x = 0 := by
  let e := LocalizedModule.equivTensorProduct S X
  rw [← LocalizedModule.equivTensorProduct_apply_mk, ← e.map_zero, e.injective.eq_iff,
    IsLocalizedModule.mk_eq_mk']
  exact IsLocalizedModule.mk'_eq_zero' (LocalizedModule.mkLinearMap S X) s

/-- A fraction is in the kernel of the canonical tensor-to-product map exactly when
its numerator has a denominator annihilating it in each coordinate, separately. -/
theorem piRightHom_localization_fraction_eq_zero_iff (x : ∀ i, M i) (s : S) :
    piRightHom R (Localization S) (Localization S) M (Localization.mk 1 s ⊗ₜ[R] x) = 0 ↔
      ∀ i, ∃ t : S, t • x i = 0 := by
  rw [piRightHom_tmul, funext_iff]
  exact forall_congr' fun i ↦ fraction_tmul_eq_zero_iff S (x i) s

/-- A fraction in the source tensor product is zero exactly when a common denominator
annihilates every component of its numerator. -/
theorem localization_pi_fraction_eq_zero_iff (x : ∀ i, M i) (s : S) :
    Localization.mk 1 s ⊗ₜ[R] x = 0 ↔ ∃ t : S, ∀ i, t • x i = 0 := by
  rw [fraction_tmul_eq_zero_iff S]
  exact exists_congr fun _ ↦ funext_iff

/-- The tensor-to-product map for a localization is injective precisely when
coordinatewise denominator torsion in the product always has a common annihilator. -/
theorem injective_piRightHom_localization_iff :
    Function.Injective (piRightHom R (Localization S) (Localization S) M) ↔
      ∀ x : ∀ i, M i, (∀ i, ∃ t : S, t • x i = 0) → ∃ t : S, ∀ i, t • x i = 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    exact (localization_pi_fraction_eq_zero_iff S M x 1).1
      (h _ ((piRightHom_localization_fraction_eq_zero_iff S M x 1).2 hx))
  · intro h z hz
    obtain ⟨x, s, rfl⟩ := exists_localization_fraction S M z
    exact (localization_pi_fraction_eq_zero_iff S M x s).2
      (h x ((piRightHom_localization_fraction_eq_zero_iff S M x s).1 hz))

end TensorProduct
