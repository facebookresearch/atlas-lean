/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.NumberTheory.NumberField.QuadraticPrimeDecomposition

/-!
# Decomposition of rational primes in a quadratic field

Let `K` be a quadratic field of discriminant `D = NumberField.discr K` and `p` a prime. By the
Kronecker symbol `(D/p)` (`MetaMathlibExt.kroneckerSym`), `p` ramifies if `(D/p) = 0`, splits into
two conjugate primes of norm `p` if `(D/p) = 1`, and is inert if `(D/p) = -1`. In particular the
splitting sign `NumberField.quadraticSplittingSign K p` is `(D/p)`.

The ring of integers is `ℤ[ω]` (`NumberField.mem_integralClosure_iff_of_sq_eq`), and the
decomposition of `p` in a monogenic quadratic field is
`NumberField.quadraticPrimeDecomposition_ramified` and its companions.
-/

@[expose] public section

set_option autoImplicit false

namespace NumberField

open Module

variable {K : Type*} [Field K] [NumberField K]

/-- A quadratic field is monogenic: `𝒪_K = ℤ[ω]` for some `ω` with `ω² + bω + c = 0`. -/
private theorem exists_adjoin_eq_top (hK : finrank ℚ K = 2) :
    ∃ (ω : integralClosure ℤ K) (b c : ℤ), Algebra.adjoin ℤ {ω} = ⊤ ∧
      ω ^ 2 + b • ω + c • 1 = 0 := by
  obtain ⟨θ, m, hθ, hm, hm1⟩ := exists_sq_eq_squarefree hK
  set w : K := if m % 4 = 1 then (1 + θ) / 2 else θ with hw
  have hmem := mem_integralClosure_iff_of_sq_eq hK hθ hm hm1
  have hwint : w ∈ integralClosure ℤ K := (hmem w).mpr ⟨0, 1, by rw [hw]; simp⟩
  have hgen : Algebra.adjoin ℤ {(⟨w, hwint⟩ : integralClosure ℤ K)} = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨a, b, hab⟩ := (hmem y).mp y.2
    have hy : y = (a : integralClosure ℤ K) + (b : integralClosure ℤ K) * ⟨w, hwint⟩ :=
      Subtype.ext (by simpa [← hw] using hab)
    rw [hy]
    exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) (Algebra.self_mem_adjoin_singleton ℤ _))
  by_cases h1 : m % 4 = 1
  · obtain ⟨k, hk⟩ : (4 : ℤ) ∣ m - 1 := by omega
    refine ⟨⟨w, hwint⟩, -1, -k, hgen, Subtype.ext ?_⟩
    have hw1 : w = (1 + θ) / 2 := by rw [hw, ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have hmk : (m : K) = 4 * k + 1 := by
      have : m = 4 * k + 1 := by omega
      rw [this]; push_cast; ring
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, zsmul_eq_mul, hw1]
    push_cast
    linear_combination (1 / 4 : K) * hθ + (1 / 4 : K) * hmk
  · refine ⟨⟨w, hwint⟩, 0, -m, hgen, Subtype.ext ?_⟩
    have hw1 : w = θ := by rw [hw, ite_eq_right_of_eq_false _ _ (eq_false h1)]
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, zsmul_eq_mul, hw1]
    push_cast
    linear_combination hθ

/-- **The splitting sign of a quadratic field is the Kronecker symbol of its discriminant.** For
a quadratic field `K` and a prime `p`, `NumberField.quadraticSplittingSign K p`, which is `1`,
`-1` or `0` as `p` splits, is inert or ramifies in `K`, equals the Kronecker symbol
`(disc K / p)`.

Source: F. Keune, *Number Fields*, Radboud University Press, 2023, Theorem 1.9 (p. 7) for
`𝒪_K = ℤ[ω]`, and Theorems 3.6 (p. 51) and 3.7 (pp. 52–53) for the factorization of `p`. -/
theorem quadraticSplittingSign_eq_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    quadraticSplittingSign K p = MetaMathlibExt.kroneckerSym (discr K) p := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot]
  exact quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp

/-- **A prime with `(D/p) = 0` ramifies** in a quadratic field `K` of discriminant `D`:
`p𝒪_K = 𝔭²` for a prime ideal `𝔭` of norm `p`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_ramified_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = 0) :
    ∃ P : Ideal (integralClosure ℤ K), P.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P ^ 2 ∧ Ideal.absNorm P = p := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_ramified hK hω hroot hp h

/-- **A prime with `(D/p) = 1` splits** in a quadratic field `K` of discriminant `D`:
`p𝒪_K = 𝔭𝔮` for distinct prime ideals `𝔭`, `𝔮` of norm `p`, and `𝔮` is the image of `𝔭` under
the nontrivial automorphism of `K`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_split_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = 1) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P * Q ∧
      Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧
      ∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 → Q = P.map (galRestrict ℤ ℚ K (integralClosure ℤ K) σ) := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_split hK hω hroot hp h

/-- **A prime with `(D/p) = -1` is inert** in a quadratic field `K` of discriminant `D`:
`p𝒪_K` is a prime ideal, of norm `p²`.

Source: Keune, *Number Fields*, Theorems 1.9, 3.6 and 3.7, as for
`NumberField.quadraticSplittingSign_eq_kroneckerSym_discr`. -/
theorem primeDecomposition_inert_of_kroneckerSym_discr (hK : finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) (h : MetaMathlibExt.kroneckerSym (discr K) p = -1) :
    (Ideal.span {(p : integralClosure ℤ K)}).IsPrime ∧
      Ideal.absNorm (Ideal.span {(p : integralClosure ℤ K)}) = p ^ 2 := by
  obtain ⟨ω, b, c, hω, hroot⟩ := exists_adjoin_eq_top hK
  rw [discr_eq_of_adjoin_eq_top hK hω hroot] at h
  exact quadraticPrimeDecomposition_inert hK hω hroot hp h

end NumberField
