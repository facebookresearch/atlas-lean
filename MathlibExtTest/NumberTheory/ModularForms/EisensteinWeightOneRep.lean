/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinWeightOneRep

open CongruenceSubgroup ModularFormClass MetaMathlibExt.DeligneSerre41

-- The matrices of `χ₁ ⊕ χ₂` are diagonal: their off-diagonal entries vanish.
example {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (diagRep χ₁ χ₂ σ : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
  rw [coe_diagRep]
  simp

-- Hecke's description of the eigenvalues gives one pair of characters for all good primes: with
-- `χ₂ = χ₁⁻¹ ε`, from `χ₁ χ₂ = ε`, the eigenvalue `a p` is `χ₁(p) + χ₂(p)` at every prime `p ∤ N`.
example (hE : EisensteinEigenvaluesWeightOne) {N : ℕ} [NeZero N] (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) 1) (hf : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n)
    (hnc : ¬∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) :
    ∃ χ₁ : DirichletCharacter ℂ N, ∀ p : ℕ, p.Prime → ¬p ∣ N →
      a p = χ₁ (p : ZMod N) + (χ₁⁻¹ * ε) (p : ZMod N) := by
  obtain ⟨χ₁, χ₂, hχ, hsum⟩ := hE N ε f hf hfε a ha hnc
  refine ⟨χ₁, fun p hp hpN ↦ ?_⟩
  rw [hsum p hp hpN, ← hχ, ← mul_assoc, inv_mul_cancel, one_mul]
