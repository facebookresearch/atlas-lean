/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Valuation.FrobeniusExists
public import Mathlib.RingTheory.Frobenius

/-!
# Arithmetic Frobenius elements at the primes of `ℚ̄`

Let `ℤ̄` be the integral closure of `ℤ` in `AlgebraicClosure ℚ`. For every prime ideal `Q` of `ℤ̄`
over a rational prime `p` there is `σ ∈ Gal(ℚ̄/ℚ)` that is an arithmetic Frobenius at `Q`: it
fixes `Q` and acts on `ℤ̄ ⧸ Q` as `x ↦ x ^ p`.

## Main results

* `AlgebraicClosure.exists_isArithFrobAt`.
* `AlgebraicClosure.existsArithFrob`.
-/

public section

namespace AlgebraicClosure

local notation "ℚ̄" => AlgebraicClosure ℚ

local notation "ℤ̄" => integralClosure ℤ (AlgebraicClosure ℚ)

/-- **Arithmetic Frobenius elements at the primes of `ℚ̄`.** Let `ℤ̄` be the integral closure of
`ℤ` in `AlgebraicClosure ℚ`, and let `Q` be a prime ideal of `ℤ̄` over a rational prime `p`. Then
there is `σ ∈ Gal(ℚ̄/ℚ)` with `σ x ≡ x ^ p mod Q` for all `x ∈ ℤ̄`: an arithmetic Frobenius
element at `Q`.

Source: recomputed. The Frobenius `x ↦ x ^ p` is an automorphism of `ℤ̄ ⧸ Q` over `𝔽_p`, since
`ℚ̄` has `p`-th roots, and the stabilizer of `Q` in the profinite group `Gal(ℚ̄/ℚ)` surjects
onto the automorphisms of `ℤ̄ ⧸ Q` over `𝔽_p`. -/
theorem exists_isArithFrobAt {p : ℕ} (hp : p.Prime) (Q : Ideal ℤ̄) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)}) :
    ∃ σ : ℚ̄ ≃ₐ[ℚ] ℚ̄, IsArithFrobAt ℤ σ Q := by
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ.symm⟩
  obtain ⟨f, hf⟩ := exists_algEquiv_quotient_frobenius hp Q
  obtain ⟨g, hg⟩ := stabilizerHom_surjective_rat p Q f
  refine ⟨g, fun b => ?_⟩
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hQ, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  rw [hcard, ← Ideal.Quotient.eq, map_pow, ← hf b, ← hg, Ideal.Quotient.stabilizerHom_apply]
  rfl

-- For every rational prime `p` there are a maximal ideal `𝔭` of `ℤ̄` over `p` and an
-- arithmetic Frobenius element at `𝔭` in `Gal(ℚ̄/ℚ)`.
theorem existsArithFrob : ∀ p : ℕ, p.Prime → ∃ 𝔭 : Ideal ℤ̄, 𝔭.IsMaximal ∧
    𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ ∃ σ : ℚ̄ ≃ₐ[ℚ] ℚ̄, IsArithFrobAt ℤ σ 𝔭 := by
  intro p hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hlo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := ℤ̄) (Ideal.span {(p : ℤ)})
  have := hQ.isPrime
  have hu : Q.under ℤ = Ideal.span {(p : ℤ)} := hlo.over.symm
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt hp Q hu
  exact ⟨Q, hQ, hu, σ, hσ⟩

end AlgebraicClosure
