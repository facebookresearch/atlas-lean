/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.Completion
public import MathlibExt.Algebra.Homology.CountableRoos.Transport
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The actual identity tail map and the Roos shift automorphism

The coefficient endomorphism acts invertibly on the original Roos
cokernel, with inverse induced by dropping the first coordinate. The
identity map on tail target sequences induces a different cokernel map
from the generic drop map: it is that drop map followed by this earned
coefficient automorphism.

In characteristic two, the corresponding source map is exactly zero
insertion. This supplies the explicit transport needed when the actual
first product-tail inclusion is computed in its natural coordinate charts.
No equality of the two cokernel maps, or of their kernel objects, is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

def zeroInsert : Sequences V →ₗ[k] Sequences V where
  toFun a
    | 0 => 0
    | n + 1 => a n
  map_add' a b := by funext n; cases n <;> rfl
  map_smul' c a := by funext n; cases n <;> simp

@[simp]
theorem zeroInsert_zero (a : Sequences V) : zeroInsert a 0 = 0 := rfl

@[simp]
theorem zeroInsert_succ (a : Sequences V) (n : ℕ) : zeroInsert a (n + 1) = a n := rfl

def liftIntoDifference (ρ : V →ₗ[k] V) : Sequences V →ₗ[k] Sequences V where
  toFun a
    | 0 => ρ (a 0) + ρ (a 0)
    | n + 1 => a n
  map_add' a b := by
    funext n
    cases n <;> simp [add_add_add_comm]
  map_smul' c a := by
    funext n
    cases n <;> simp [smul_add]

theorem difference_liftIntoDifference (ρ : V →ₗ[k] V) :
    (difference ρ).comp (liftIntoDifference ρ) = tailDifference ρ := by
  ext a n
  cases n <;> simp [difference_apply, liftIntoDifference]

def dropCokernel (ρ : V →ₗ[k] V) : Cokernel ρ →ₗ[k] Cokernel ρ :=
  (difference ρ).range.liftQ ((difference ρ).range.mkQ.comp drop) (by
    rintro _ ⟨a, rfl⟩
    apply Submodule.Quotient.eq_zero_iff_mem.mpr
    exact ⟨drop a, rfl⟩)

@[simp]
theorem dropCokernel_mkQ (ρ : V →ₗ[k] V) (a : Sequences V) :
    dropCokernel ρ ((difference ρ).range.mkQ a) =
      (difference ρ).range.mkQ (drop a) := rfl

def coefficientCokernel (ρ : V →ₗ[k] V) : Cokernel ρ →ₗ[k] Cokernel ρ :=
  cokernelMap ρ ρ ρ rfl

@[simp]
theorem coefficientCokernel_mkQ (ρ : V →ₗ[k] V) (a : Sequences V) :
    coefficientCokernel ρ ((difference ρ).range.mkQ a) =
      (difference ρ).range.mkQ (sequenceMap ρ a) := rfl

theorem mkQ_coefficient_drop (ρ : V →ₗ[k] V) (a : Sequences V) :
    (difference ρ).range.mkQ (sequenceMap ρ (drop a)) = (difference ρ).range.mkQ a := by
  have h : sequenceMap ρ (drop a) = a - difference ρ a := by
    funext n
    simp only [sequenceMap_apply, drop_apply, difference_apply, Pi.sub_apply]
    abel
  rw [h, map_sub]
  have hz : (difference ρ).range.mkQ (difference ρ a) = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr ⟨a, rfl⟩
  rw [hz, sub_zero]

theorem coefficient_dropCokernel (ρ : V →ₗ[k] V) :
    (coefficientCokernel ρ).comp (dropCokernel ρ) = LinearMap.id := by
  ext q
  obtain ⟨a, rfl⟩ := (difference ρ).range.mkQ_surjective q
  exact mkQ_coefficient_drop ρ a

theorem drop_coefficientCokernel (ρ : V →ₗ[k] V) :
    (dropCokernel ρ).comp (coefficientCokernel ρ) = LinearMap.id := by
  ext q
  obtain ⟨a, rfl⟩ := (difference ρ).range.mkQ_surjective q
  change (difference ρ).range.mkQ (drop (sequenceMap ρ a)) = _
  exact mkQ_coefficient_drop ρ a

def coefficientCokernelEquiv (ρ : V →ₗ[k] V) : Cokernel ρ ≃ₗ[k] Cokernel ρ :=
  LinearEquiv.ofLinearMap (coefficientCokernel ρ) (dropCokernel ρ)
    (coefficient_dropCokernel ρ) (drop_coefficientCokernel ρ)

def identityTailCokernel (ρ : V →ₗ[k] V) : TailCokernel ρ →ₗ[k] Cokernel ρ :=
  (tailDifference ρ).range.liftQ (difference ρ).range.mkQ (by
    rintro _ ⟨a, rfl⟩
    apply Submodule.Quotient.eq_zero_iff_mem.mpr
    refine ⟨liftIntoDifference ρ a, ?_⟩
    exact congrArg (fun f => f a) (difference_liftIntoDifference ρ))

@[simp]
theorem identityTailCokernel_mkQ (ρ : V →ₗ[k] V) (a : Sequences V) :
    identityTailCokernel ρ ((tailDifference ρ).range.mkQ a) =
      (difference ρ).range.mkQ a := rfl

/-- The literal identity-induced map is transported from drop by the
coefficient automorphism, rather than asserted to equal drop. -/
theorem identityTailCokernel_eq_coefficient_drop (ρ : V →ₗ[k] V) :
    identityTailCokernel ρ = (coefficientCokernel ρ).comp (tailToCokernel ρ) := by
  ext q
  obtain ⟨a, rfl⟩ := (tailDifference ρ).range.mkQ_surjective q
  exact (mkQ_coefficient_drop ρ a).symm

section CharacteristicTwo

variable [CharP k 2]

theorem add_self_eq_zero (x : V) : x + x = 0 := by
  calc
    x + x = (2 : k) • x := by rw [two_smul]
    _ = 0 := by rw [CharP.cast_eq_zero k 2, zero_smul]

theorem liftIntoDifference_eq_zeroInsert (ρ : V →ₗ[k] V) :
    liftIntoDifference ρ = zeroInsert := by
  ext a n
  cases n with
  | zero => exact add_self_eq_zero (ρ (a 0))
  | succ n => rfl

theorem difference_zeroInsert (ρ : V →ₗ[k] V) :
    (difference ρ).comp zeroInsert = tailDifference ρ := by
  rw [← liftIntoDifference_eq_zeroInsert ρ]
  exact difference_liftIntoDifference ρ

end CharacteristicTwo

end LinearMap.CountableRoos

namespace ModuleCat.CountableRoos

open LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

def coefficientCokernelIso (ρ : V →ₗ[k] V) :
    ModuleCat.of k (Cokernel ρ) ≅ ModuleCat.of k (Cokernel ρ) :=
  (coefficientCokernelEquiv ρ).toModuleIso

def identityAdjacentCompletion (ρ : V →ₗ[k] V) :
    (completionShortComplex ρ).X₁ ⟶ ModuleCat.of k (Cokernel ρ) :=
  (completionShortComplex ρ).f ≫ ModuleCat.ofHom (identityTailCokernel ρ)

@[reassoc]
theorem identityAdjacentCompletion_eq (ρ : V →ₗ[k] V) :
    adjacentCompletion ρ ≫ (coefficientCokernelIso ρ).hom =
      identityAdjacentCompletion ρ := by
  ext q
  exact (congrArg (fun f => f q.val) (identityTailCokernel_eq_coefficient_drop ρ)).symm

/-- The two adjacent kernels are compared through the earned actual
target automorphism and explicit map equation. -/
def identityAdjacentKernelIso (ρ : V →ₗ[k] V) :
    AdjacentKernel ρ ≅ kernel (identityAdjacentCompletion ρ) :=
  kernel.mapIso (adjacentCompletion ρ) (identityAdjacentCompletion ρ)
    (Iso.refl _) (coefficientCokernelIso ρ)
    (by simpa only [Iso.refl_hom, Category.id_comp] using identityAdjacentCompletion_eq ρ)

end ModuleCat.CountableRoos
