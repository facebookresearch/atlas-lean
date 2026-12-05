/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.WeightOneLiftComparison

open Polynomial MetaMathlibExt.FrobeniusFillsImage MetaMathlibExt.WeightOneLiftComparison

/-- A representation with open kernel has finite image: `ρ g ^ [GQ : ker ρ] = 1`. -/
example {G : Type} [Group G] (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (h : IsOpen (ρ.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ρ g ^ ρ.ker.index = 1 :=
  (pow_index_ker_eq_one ρ h g).1

section Comparison

variable (hCheb : ChebotarevFrob) {O F₀ F₁ : Type} [CommRing O] [Field F₀] [CharZero F₀]
  [CommRing F₁] (ι₀ : O →+* F₀) (ι₁ : O →+* F₁) (hι₁ : Function.Injective ι₁)
  (ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) F₀)
  (ρ₁ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) F₁)
  (h₀ : IsOpen (ρ₀.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
  (h₁ : IsOpen (ρ₁.ker : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)))
  (S : Finset ℕ) (P : ℕ → O[X])
  (hP₀ : ∀ p : ℕ, p.Prime → p ∉ S →
    ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₀ σ : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = (P p).map ι₀)
  (hP₁ : ∀ p : ℕ, p.Prime → p ∉ S →
    ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
      𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ₁ σ : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = (P p).map ι₁)

include hCheb hι₁ h₀ h₁ hP₀ hP₁ in
/-- The first part of the comparison is one-way: the kernel of `ρ₁` lies in the kernel of `ρ₀`. -/
example : ρ₁.ker ≤ ρ₀.ker := fun τ hτ =>
  MonoidHom.mem_ker.mpr
    ((eq_one_and_charpolyRev_eq_of_chebotarev hCheb ι₀ ι₁ hι₁ ρ₀ ρ₁ h₀ h₁ S P hP₀ hP₁ τ).1
      (MonoidHom.mem_ker.mp hτ))

include hCheb hι₁ h₀ h₁ hP₀ hP₁ in
/-- The second part transfers a specified polynomial `Q` from `ρ₁` to `ρ₀`. -/
example (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (Q : O[X])
    (hQ : (ρ₁ τ : Matrix (Fin 2) (Fin 2) F₁).charpolyRev = Q.map ι₁) :
    (ρ₀ τ : Matrix (Fin 2) (Fin 2) F₀).charpolyRev = Q.map ι₀ :=
  (eq_one_and_charpolyRev_eq_of_chebotarev hCheb ι₀ ι₁ hι₁ ρ₀ ρ₁ h₀ h₁ S P hP₀ hP₁ τ).2 Q hQ

end Comparison
