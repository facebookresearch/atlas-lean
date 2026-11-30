/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Formal smoothness of a localized hypersurface ascends along base change

Let `A → L` be a ring map, `f, g ∈ A[X_σ]`, and `B = A[X_σ]/(f)`. If the localization `B_g` is
formally smooth over `A`, then `(L[X_σ]/(f_L))_{g_L}`, with `f_L, g_L` the images of `f, g`, is
formally smooth over `L`
(`MvPolynomial.formallySmooth_localization_away_map`). The proof checks the lifting property: an
`L`-algebra map to a square-zero quotient restricts to an `A`-algebra map out of `B_g`, which lifts,
and the lift is determined by the images of the variables.
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

variable {σ A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- **Formal smoothness of a localized hypersurface ascends along base change.** Let `A → L` be a
ring map and `f, g ∈ A[X_σ]`. If the localization of `A[X_σ]/(f)` away from the class of `g` is
formally smooth over `A`, then the localization of `L[X_σ]/(f_L)` away from the class of `g_L` is
formally smooth over `L`, where `f_L` and `g_L` are the images of `f` and `g` in `L[X_σ]`. -/
theorem formallySmooth_localization_away_map (f g : MvPolynomial σ A)
    [Algebra.FormallySmooth A (Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) g))] :
    Algebra.FormallySmooth L (Localization.Away (Ideal.Quotient.mk
      (Ideal.span {map (algebraMap A L) f}) (map (algebraMap A L) g))) := by
  set fL := map (algebraMap A L) f
  set gL := map (algebraMap A L) g
  set B := MvPolynomial σ A ⧸ Ideal.span {f}
  set BL := MvPolynomial σ L ⧸ Ideal.span {fL}
  set S := Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) g)
  set SL := Localization.Away (Ideal.Quotient.mk (Ideal.span {fL}) gL)
  -- the comparison map `S → SL` over `A`
  have key : ∀ p : MvPolynomial σ L,
      aeval (fun i => algebraMap BL SL (Ideal.Quotient.mk _ (X i))) p =
        algebraMap BL SL (Ideal.Quotient.mk _ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, IsScalarTower.algebraMap_apply L BL SL]; rfl
    | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
    | mul_X p i hp => rw [map_mul, hp, aeval_X, ← map_mul, ← map_mul]
  let ψ₀ : MvPolynomial σ A →ₐ[A] SL :=
    aeval fun i => algebraMap BL SL (Ideal.Quotient.mk _ (X i))
  have hψ₀ : ∀ p, ψ₀ p = algebraMap BL SL (Ideal.Quotient.mk _ (map (algebraMap A L) p)) :=
    fun p => by rw [← key, aeval_map_algebraMap]
  let ψ₁ : B →ₐ[A] SL := Ideal.Quotient.liftₐ _ ψ₀ fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hψ₀ f, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero, mul_zero]
  have hψ₁ : ∀ p, ψ₁ (Ideal.Quotient.mk _ p) = ψ₀ p := fun _ => rfl
  let ι : S →ₐ[A] SL := IsLocalization.liftAlgHom (M := Submonoid.powers (Ideal.Quotient.mk _ g))
    (f := ψ₁) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow, hψ₁, hψ₀]
      exact (IsLocalization.Away.algebraMap_isUnit _).pow n)
  have hι : ∀ p, ι (algebraMap B S (Ideal.Quotient.mk _ p)) = ψ₀ p := fun p =>
    IsLocalization.lift_eq _ _
  -- the lifting property
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI χ => ?_
  let _ : Algebra A C := ((algebraMap L C).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ℓ, hℓ⟩ := Algebra.FormallySmooth.comp_surjective A S I hI
    ((χ.restrictScalars A).comp ι)
  set c : σ → C := fun i => ℓ (algebraMap B S (Ideal.Quotient.mk _ (X i)))
  have hc : ∀ p : MvPolynomial σ A, aeval c p = ℓ (algebraMap B S (Ideal.Quotient.mk _ p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, ← ℓ.commutes a, IsScalarTower.algebraMap_apply A B S]; rfl
    | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
    | mul_X p i hp => rw [map_mul, hp, aeval_X, map_mul, map_mul, map_mul]
  let χ₁ : BL →ₐ[L] C := Ideal.Quotient.liftₐ _ (aeval c) fun a ha => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, aeval_map_algebraMap, hc,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero, map_zero,
      mul_zero]
  let χ₂ : SL →ₐ[L] C := IsLocalization.liftAlgHom
    (M := Submonoid.powers (Ideal.Quotient.mk _ gL)) (f := χ₁) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow n ?_
      change IsUnit (aeval c gL)
      rw [aeval_map_algebraMap, hc]
      exact (IsLocalization.Away.algebraMap_isUnit _).map ℓ)
  refine ⟨χ₂, IsLocalization.algHom_ext
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {fL}) gL)) ?_⟩
  refine Ideal.Quotient.algHom_ext L (I := Ideal.span {fL}) (MvPolynomial.algHom_ext fun i => ?_)
  change Ideal.Quotient.mk I (χ₂ (algebraMap BL SL (Ideal.Quotient.mk _ (X i)))) =
    χ (algebraMap BL SL (Ideal.Quotient.mk _ (X i)))
  have hχ₂ : ∀ y, χ₂ (algebraMap BL SL y) = χ₁ y := fun y => IsLocalization.lift_eq _ _
  rw [hχ₂]
  change Ideal.Quotient.mk I (aeval c (X i)) = _
  rw [aeval_X]
  have := congrArg (fun φ => φ (algebraMap B S (Ideal.Quotient.mk _ (X i)))) hℓ
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.restrictScalars_apply] at this
  rw [this, hι, hψ₀, map_X]

end MvPolynomial
