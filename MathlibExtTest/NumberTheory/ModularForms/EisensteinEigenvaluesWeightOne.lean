/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinEigenvaluesWeightOne

open CongruenceSubgroup ModularFormClass MetaMathlibExt.DeligneSerre41

-- Hecke's description of the eigenvalues, now with no hypothesis: with `χ₂ = χ₁⁻¹ ε`, the
-- eigenvalue `a p` is `χ₁(p) + χ₂(p)` at every prime `p ∤ N`.
example {N : ℕ} [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1)
    (hf : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ χ₁ : DirichletCharacter ℂ N, ∀ p : ℕ, p.Prime → ¬p ∣ N →
      a p = χ₁ (p : ZMod N) + (χ₁⁻¹ * ε) (p : ZMod N) := by
  obtain ⟨χ₁, χ₂, hχ, hsum⟩ := eisensteinEigenvaluesWeightOne N ε f hf hfε a ha hnc
  refine ⟨χ₁, fun p hp hpN ↦ ?_⟩
  rw [hsum p hp hpN, ← hχ, ← mul_assoc, inv_mul_cancel, one_mul]

-- The representation of Théorème 4.1 for a form that is not a cusp form, with no hypothesis on the
-- eigenvalues: its traces at the Frobenius elements over a prime `p ∤ N` are `a p`.
example {N : ℕ} [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1)
    (hf : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℂ,
      ∀ p : ℕ, p.Prime → ¬p ∣ N →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} →
          ∀ σ, IsArithFrobAt ℤ σ 𝔭 → (ρ σ : Matrix (Fin 2) (Fin 2) ℂ).trace = a p := by
  obtain ⟨ρ, -, -, hρ, -⟩ := exists_galoisRep_of_not_cuspForm_unconditional ε f hf hfε a ha hnc
  exact ⟨ρ, fun p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ ↦ ((hρ p hp hpN 𝔭 h𝔭 hp𝔭).2 σ hσ).1⟩
