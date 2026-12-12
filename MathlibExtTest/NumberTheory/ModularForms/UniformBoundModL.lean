/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL

open MetaMathlibExt.UniformBoundModL

-- `primeRatio` is monotone.
example (s : ℝ) (hs : 1 < s) : primeRatio {2} s ≤ primeRatio {2, 3} s :=
  primeRatio_mono (fun _ _ hp ↦ Or.inl hp) hs

-- The density form of Chebotarev implies the Frobenius form.
example (h : ChebotarevDensity) : MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob :=
  chebotarevFrob_of_chebotarevDensity h

-- Through the Frobenius form, the density form gives an arithmetic Frobenius element above a
-- prime different from `2` (the predicate at `U = ⊤`, `S = {2}`, `g = 1`).
example (h : ChebotarevDensity) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
      𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ 𝔭 := by
  obtain ⟨p, hp, hpS, 𝔭, h𝔭, hunder, σ, hσ, -⟩ :=
    chebotarevFrob_of_chebotarevDensity h ⊤ (by simp) inferInstance {2} 1
  exact ⟨p, hp, by simpa using hpS, 𝔭, h𝔭, hunder, σ, hσ⟩

-- The empty set has upper density at most `0`.
example : UpperDensityLE (∅ : Set ℕ) 0 := by
  intro η' hη'
  refine Filter.Eventually.of_forall fun s => ?_
  have : IsEmpty {p : ℕ // p.Prime ∧ p ∈ (∅ : Set ℕ)} := ⟨fun x => x.2.2⟩
  rw [primeRatio, tsum_empty, zero_div]
  exact hη'.le

-- `frobPrimes` excludes the primes of `S`.
example {G : Type*} [Group G] (φ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* G)
    (C : Set G) (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) : p ∉ frobPrimes φ C S :=
  fun h => h.1 hp
