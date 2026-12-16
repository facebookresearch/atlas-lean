/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.FrobeniusFillsImage

open MetaMathlibExt.FrobeniusFillsImage

-- The trivial representation has open kernel.
example : IsOpen ((1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℚ).ker :
    Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  rw [MonoidHom.ker_one]
  exact isOpen_univ

/-- `ChebotarevFrob` at `U = ⊤`, `S = {2}` and `g = 1` gives a prime `p ≠ 2`, a maximal ideal of
`ℤ̄` over `p` and an arithmetic Frobenius element at it. -/
example (h : ChebotarevFrob) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
        𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧
        ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 := by
  obtain ⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, -⟩ :=
    h ⊤ (by simp) inferInstance {2} 1
  exact ⟨p, hp, by simpa using hpS, 𝔭, h𝔭, hp𝔭, σ, hσ⟩
