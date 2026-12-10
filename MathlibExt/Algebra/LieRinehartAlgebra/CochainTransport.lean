/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeCochain

/-!
# Transport of Lie–Rinehart cochains

An equivalence over `σ : A₁ ≃ₐ[R] A₂` acts on forms by applying `σ` to the output and the
inverse Lie–Rinehart equivalence to every input. Bracket and anchor compatibility give the
commuting squares with both coboundaries. The coefficient and Lie-carrier universes on the two
sides need not coincide.
-/

public section

open scoped LieRing
open LieRinehartCohomology

namespace LieRinehartAlgebra

variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [CommRing A₂]
  [Algebra R A₁] [Algebra R A₂] {L₁ L₂ : Type*}
  [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]

/-- An `R`-Lie equivalence intertwining scalar multiplication and the two coefficient actions. -/
structure Equiv (σ : A₁ ≃ₐ[R] A₂) (L₁ L₂ : Type*)
    [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
    extends L₁ ≃ₗ⁅R⁆ L₂ where
  /-- Semilinearity over the coefficient equivalence. -/
  map_coeff_smul' (a : A₁) (x : L₁) : toLieEquiv (a • x) = σ a • toLieEquiv x
  /-- Equivariance for the heterogeneous anchor action. -/
  map_anchor' (x : L₁) (a : A₁) : σ ⁅x, a⁆ = ⁅toLieEquiv x, σ a⁆

namespace Equiv

variable {σ : A₁ ≃ₐ[R] A₂}

instance : CoeFun (Equiv σ L₁ L₂) (fun _ ↦ L₁ → L₂) := ⟨fun E ↦ E.toLieEquiv⟩

/-- The Lie carrier map is semilinear over `σ`: it sends `a • x` to `σ a • E x`. -/
lemma map_coeff_smul (E : Equiv σ L₁ L₂) (a : A₁) (x : L₁) : E (a • x) = σ a • E x :=
  E.map_coeff_smul' a x

/-- Applying `σ` to the anchor action of `x` on `a` gives the action of `E x` on `σ a`. -/
lemma map_anchor (E : Equiv σ L₁ L₂) (x : L₁) (a : A₁) : σ ⁅x, a⁆ = ⁅E x, σ a⁆ :=
  E.map_anchor' x a

/-- The Mathlib `LieRinehartAlgebra.Hom` over `σ.toAlgHom` whose carrier map is the
forward Lie algebra equivalence of `E`. -/
def toHom (E : Equiv σ L₁ L₂) : Hom σ.toAlgHom L₁ L₂ where
  toLieHom := E.toLieEquiv.toLieHom
  map_smul_apply' := E.map_coeff_smul
  apply_lie' a x := E.map_anchor x a

/-- The bundled Lie–Rinehart morphism `E.toHom` sends `x` to the forward value `E x`. -/
@[simp] lemma toHom_apply (E : Equiv σ L₁ L₂) (x : L₁) : E.toHom x = E x := by rfl

/-- The inverse Lie–Rinehart equivalence over the inverse coefficient equivalence. -/
def inverse (E : Equiv σ L₁ L₂) : Equiv σ.symm L₂ L₁ where
  toLieEquiv := E.toLieEquiv.symm
  map_coeff_smul' b y := by
    apply E.toLieEquiv.injective
    change E.toLieEquiv (E.toLieEquiv.symm (b • y)) = E (σ.symm b • E.toLieEquiv.symm y)
    rw [E.map_coeff_smul, E.toLieEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact congrArg (b • ·) (E.toLieEquiv.apply_symm_apply y).symm
  map_anchor' y b := by
    apply σ.injective
    change σ (σ.symm ⁅y, b⁆) = σ ⁅E.toLieEquiv.symm y, σ.symm b⁆
    rw [E.map_anchor, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact congrArg (fun x ↦ ⁅x, b⁆) (E.toLieEquiv.apply_symm_apply y).symm

/-- Applying the inverse Lie–Rinehart equivalence after the forward map recovers the source input.
-/
@[simp] lemma inverse_apply_apply (E : Equiv σ L₁ L₂) (x : L₁) : E.inverse (E x) = x :=
  E.toLieEquiv.symm_apply_apply x

/-- Applying the forward Lie–Rinehart equivalence after the inverse recovers the target input. -/
@[simp] lemma apply_inverse_apply (E : Equiv σ L₁ L₂) (y : L₂) : E (E.inverse y) = y :=
  E.toLieEquiv.apply_symm_apply y

/-- Inverting the Lie–Rinehart equivalence twice gives the original map on Lie algebra inputs. -/
@[simp] lemma inverse_inverse_apply (E : Equiv σ L₁ L₂) (x : L₁) : E.inverse.inverse x = E x :=
  by rfl

private def transportOne (E : Equiv σ L₁ L₂) (α : OneCochain A₁ L₁) : OneCochain A₂ L₂ where
  toFun y := σ (α (E.inverse y))
  map_add' y z := by
    change σ (α (E.inverse.toLieEquiv (y + z))) =
      σ (α (E.inverse.toLieEquiv y)) + σ (α (E.inverse.toLieEquiv z))
    simp only [map_add]
  map_smul' b y := by
    change σ (α (E.inverse (b • y))) = b • σ (α (E.inverse y))
    simp only [E.inverse.map_coeff_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.apply_symm_apply]

/-- Transport of one-cochains by `α ↦ σ ∘ α ∘ E⁻¹`, as an `R`-linear equivalence. -/
def oneCochainLinearEquiv (E : Equiv σ L₁ L₂) : OneCochain A₁ L₁ ≃ₗ[R] OneCochain A₂ L₂ where
  toFun := transportOne E
  invFun := transportOne E.inverse
  left_inv α := by ext x; simp [transportOne]
  right_inv α := by ext x; simp [transportOne]
  map_add' α β := by
    apply LinearMap.ext
    intro y
    exact map_add σ (α (E.inverse y)) (β (E.inverse y))
  map_smul' r α := by
    apply LinearMap.ext
    intro y
    exact σ.toLinearEquiv.map_smul r (α (E.inverse y))

/-- The transported one-cochain at `y` is `σ (α (E.inverse y))`. -/
@[simp] lemma oneCochainLinearEquiv_apply (E : Equiv σ L₁ L₂) (α : OneCochain A₁ L₁) (y : L₂) :
    E.oneCochainLinearEquiv α y = σ (α (E.inverse y)) := by rfl

/-- Inverse transport of a one-cochain `β` evaluates it at `E x` and applies `σ.symm`. -/
@[simp] lemma oneCochainLinearEquiv_symm_apply (E : Equiv σ L₁ L₂)
    (β : OneCochain A₂ L₂) (x : L₁) : E.oneCochainLinearEquiv.symm β x = σ.symm (β (E x)) := by rfl

private def transportTwo (E : Equiv σ L₁ L₂) (ω : TwoCochain A₁ L₁) : TwoCochain A₂ L₂ where
  toFun tuple := σ (ω (E.inverse ∘ tuple))
  map_update_add' tuple i y z := by
    change σ (ω (E.inverse.toLieEquiv ∘ Function.update tuple i (y + z))) =
      σ (ω (E.inverse.toLieEquiv ∘ Function.update tuple i y)) +
        σ (ω (E.inverse.toLieEquiv ∘ Function.update tuple i z))
    simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' tuple i b y := by
    change σ (ω (E.inverse ∘ Function.update tuple i (b • y))) =
      b • σ (ω (E.inverse ∘ Function.update tuple i y))
    simp only [Function.comp_update, E.inverse.map_coeff_smul, AlternatingMap.map_update_smul,
      smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]
  map_eq_zero_of_eq' tuple i j hij hne :=
    (congrArg σ (ω.map_eq_zero_of_eq _ (congrArg E.inverse hij) hne)).trans (map_zero σ)

/-- Transport of alternating two-cochains by applying `E⁻¹` in each slot and `σ` to the value. -/
def twoCochainLinearEquiv (E : Equiv σ L₁ L₂) : TwoCochain A₁ L₁ ≃ₗ[R] TwoCochain A₂ L₂ where
  toFun := transportTwo E
  invFun := transportTwo E.inverse
  left_inv ω := by
    apply AlternatingMap.ext
    intro tuple
    change σ.symm (σ (ω (E.inverse ∘ E ∘ tuple))) = ω tuple
    rw [AlgEquiv.symm_apply_apply]
    exact congrArg ω (funext fun i ↦ E.inverse_apply_apply (tuple i))
  right_inv ω := by
    apply AlternatingMap.ext
    intro tuple
    change σ (σ.symm (ω (E ∘ E.inverse ∘ tuple))) = ω tuple
    rw [AlgEquiv.apply_symm_apply]
    exact congrArg ω (funext fun i ↦ E.apply_inverse_apply (tuple i))
  map_add' ω η := by
    apply AlternatingMap.ext
    intro tuple
    exact map_add σ (ω (E.inverse ∘ tuple)) (η (E.inverse ∘ tuple))
  map_smul' r ω := by
    apply AlternatingMap.ext
    intro tuple
    exact σ.toLinearEquiv.map_smul r (ω (E.inverse ∘ tuple))

/-- Forward transport of a two-cochain applies `E.inverse` to both inputs, then `σ` to its value. -/
@[simp] lemma twoCochainLinearEquiv_apply (E : Equiv σ L₁ L₂) (ω : TwoCochain A₁ L₁) (y z : L₂) :
    E.twoCochainLinearEquiv ω ![y, z] = σ (ω ![E.inverse y, E.inverse z]) := by
  change σ (ω (E.inverse ∘ ![y, z])) = _
  apply congrArg (fun v ↦ σ (ω v))
  funext i
  fin_cases i <;> rfl

/-- Inverse transport of a two-cochain applies `E` to both inputs, then `σ.symm` to its value. -/
@[simp] lemma twoCochainLinearEquiv_symm_apply (E : Equiv σ L₁ L₂)
    (ω : TwoCochain A₂ L₂) (x y : L₁) :
    E.twoCochainLinearEquiv.symm ω ![x, y] = σ.symm (ω ![E x, E y]) := by
  change σ.symm (ω (E ∘ ![x, y])) = _
  apply congrArg (fun v ↦ σ.symm (ω v))
  funext i
  fin_cases i <;> rfl

section Differential

variable [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
  [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂] (E : Equiv σ L₁ L₂)

/-- Transport commutes with the degree-zero coboundary. -/
lemma d₀₁_natural (f : A₁) :
    d₀₁ R (L := L₂) (σ f) = E.oneCochainLinearEquiv (d₀₁ R f) := by
  apply LinearMap.ext
  intro y
  simp only [oneCochainLinearEquiv_apply, d₀₁_apply, E.map_anchor, apply_inverse_apply]

/-- Transport commutes with the degree-one coboundary. -/
lemma d₁₂_natural (α : OneCochain A₁ L₁) :
    d₁₂ R (E.oneCochainLinearEquiv α) = E.twoCochainLinearEquiv (d₁₂ R α) := by
  apply twoCochain_ext
  intro y z
  simp only [d₁₂_apply, oneCochainLinearEquiv_apply, twoCochainLinearEquiv_apply, map_sub,
    E.map_anchor, apply_inverse_apply]
  exact congrArg (fun x ↦ ⁅y, σ (α (E.inverse z))⁆ - ⁅z, σ (α (E.inverse y))⁆ - σ (α x))
    (E.inverse.toLieEquiv.map_lie y z)

/-- Inverse transport commutes with the degree-zero coboundary. -/
lemma d₀₁_natural_symm (f : A₂) :
    d₀₁ R (L := L₁) (σ.symm f) = E.oneCochainLinearEquiv.symm (d₀₁ R f) := by
  apply E.oneCochainLinearEquiv.injective
  simpa only [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] using
    (E.d₀₁_natural (σ.symm f)).symm

/-- Inverse transport commutes with the degree-one coboundary. -/
lemma d₁₂_natural_symm (β : OneCochain A₂ L₂) :
    d₁₂ R (E.oneCochainLinearEquiv.symm β) = E.twoCochainLinearEquiv.symm (d₁₂ R β) := by
  apply E.twoCochainLinearEquiv.injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (E.d₁₂_natural (E.oneCochainLinearEquiv.symm β)).symm

private lemma isZero_h1_forward (E : Equiv σ L₁ L₂)
    (h : CategoryTheory.Limits.IsZero (lowDegreeH1 R (A := A₁) (L := L₁))) :
    CategoryTheory.Limits.IsZero (lowDegreeH1 R (A := A₂) (L := L₂)) := by
  rw [isZero_lowDegreeH1_iff] at h ⊢
  intro β hβ
  have hα : d₁₂ R ((oneCochainLinearEquiv E).symm β) = 0 := by
    rw [E.d₁₂_natural_symm, hβ, map_zero]
  obtain ⟨f, hf⟩ := h _ hα
  exact ⟨σ f, by rw [E.d₀₁_natural, hf, LinearEquiv.apply_symm_apply]⟩

/-- A Lie–Rinehart equivalence preserves and reflects vanishing of degree-one cohomology. -/
lemma isZero_h1_iff (E : Equiv σ L₁ L₂) :
    CategoryTheory.Limits.IsZero (lowDegreeH1 R (A := A₁) (L := L₁)) ↔
    CategoryTheory.Limits.IsZero (lowDegreeH1 R (A := A₂) (L := L₂)) :=
  ⟨isZero_h1_forward E, isZero_h1_forward E.inverse⟩

end Differential

end Equiv
end LieRinehartAlgebra
