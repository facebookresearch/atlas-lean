/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FrobeniusTrace
public import MathlibExt.RingTheory.Valuation.LiesOverPrime
import Mathlib.RingTheory.Valuation.LocalSubring
import MathlibExt.RingTheory.Valuation.InertiaRootsOfUnity

/-!
# Frobenius elements on roots of unity whose order is a unit of the valuation subring

Let `L/K` be fields, `A` a valuation subring of `L` and `σ : L ≃ₐ[K] L` a Frobenius at `q` for
`A` (`ValuationSubring.IsFrobeniusAt`: `σ` lies in the decomposition subgroup of `A` and acts on
the residue field of `A` by `x ↦ x ^ q`). This file shows that `σ ζ = ζ ^ q` for every root of
unity `ζ` of `L` whose order is a unit of `A`: the roots of unity of such an order are distinct
modulo the maximal ideal of `A`, and `σ ζ` and `ζ ^ q` agree modulo it. The last step is
`ValuationSubring.eq_one_of_pow_eq_one_of_residue_eq_one`, shared with the action of inertia on
roots of unity in `RingTheory/Valuation/InertiaRootsOfUnity`. This is the analogue, for valuation
subrings, of Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`. It also shows that a valuation
subring lies over at most one rational prime.

## Main results

* `ValuationSubring.IsFrobeniusAt.apply_of_pow_eq_one`: `σ ζ = ζ ^ q`.
* `ValuationSubring.LiesOverPrime.eq_of_liesOverPrime`: a valuation subring lying over two primes
  `p` and `q` has `p = q`.

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, 2020,
  https://www.jmilne.org/math/CourseNotes/ANT.pdf: the Frobenius element, p. 141, and
  Example 8.18, p. 143 (in `ℚ(ζ_n)`, for a prime `p ∤ n`, the Frobenius element at `p` maps
  `ζ_n` to `ζ_n ^ p`).
-/

public section

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A Frobenius element raises roots of unity whose order is a unit of the valuation subring to
the `q`-th power.** Let `K` and `L` be fields with `[Algebra K L]`, let `A` be a valuation subring
of `L`, let `q : ℕ`, and let `σ : L ≃ₐ[K] L` be a Frobenius at `q` for `A` (`A.IsFrobeniusAt σ q`:
`σ` lies in the decomposition subgroup of `A` and acts on the residue field of `A` by
`x ↦ x ^ q`). Let `n : ℕ` be such that `(n : L) ∉ A.nonunits`, that is, `n` is a unit of `A`, and
let `ζ : L` satisfy `ζ ^ n = 1`. Then `σ ζ = ζ ^ q`.

Source: J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 8.18, p. 143, for the
Frobenius element at a prime `p ∤ n` of `ℚ(ζ_n)`; the proof here compares `σ ζ` with `ζ ^ q`
modulo the maximal ideal of `A`. -/
theorem IsFrobeniusAt.apply_of_pow_eq_one {A : ValuationSubring L} {σ : L ≃ₐ[K] L} {q : ℕ}
    (hσ : A.IsFrobeniusAt σ q) {n : ℕ} (hn : (n : L) ∉ A.nonunits) {ζ : L} (hζ : ζ ^ n = 1) :
    σ ζ = ζ ^ q := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hn
    rw [Nat.cast_zero, mem_nonunits_iff, map_zero]
    exact zero_lt_one
  have hζ0 : ζ ≠ 0 := (IsUnit.of_pow_eq_one hζ hn0).ne_zero
  have mem : ∀ x : L, x ^ n = 1 → x ∈ A := fun x hx => by
    have hint : IsIntegral A x :=
      IsIntegral.of_pow (Nat.pos_of_ne_zero hn0) (by rw [hx]; exact isIntegral_one)
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact y.2
  set g : A.decompositionSubgroup K := ⟨σ, hσ.mem_decompositionSubgroup⟩ with hg
  set a : A := ⟨ζ, mem ζ hζ⟩ with ha
  set b : A := ⟨ζ⁻¹, mem ζ⁻¹ (by rw [inv_pow, hζ, inv_one])⟩ with hb
  set e : A := g • a * b ^ q with he
  have hga : ((g • a : A) : L) = σ ζ := rfl
  have he_coe : (e : L) = σ ζ * ζ⁻¹ ^ q := by
    rw [he, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hga]
  have hab : a * b = 1 := Subtype.ext (by
    rw [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ hζ0)
  have hen : e ^ n = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, he_coe, OneMemClass.coe_one, mul_pow, ← map_pow, hζ, map_one,
      ← pow_mul, mul_comm q n, pow_mul, inv_pow, hζ, inv_one, one_pow, one_mul])
  have hres : IsLocalRing.residue A e = 1 := by
    rw [he, map_mul, map_pow, IsLocalRing.ResidueField.residue_smul, hσ.smul_residue_eq,
      ← mul_pow, ← map_mul, hab, map_one, one_pow]
  have h1 : σ ζ * ζ⁻¹ ^ q = 1 := by
    rw [← he_coe, eq_one_of_pow_eq_one_of_residue_eq_one hn hen hres, OneMemClass.coe_one]
  calc σ ζ = σ ζ * ζ⁻¹ ^ q * ζ ^ q := by
        rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero q hζ0), mul_one]
    _ = ζ ^ q := by rw [h1, one_mul]

/-- **A valuation subring lies over at most one rational prime.** Let `L` be a field, `A` a
valuation subring of `L`, and `p` and `q` primes such that `A` lies over both
(`A.LiesOverPrime p` and `A.LiesOverPrime q`: `(p : L)` and `(q : L)` are nonunits of `A`). Then
`p = q`: otherwise `1` would be a combination of `p` and `q` with integer coefficients, hence a
nonunit. -/
theorem LiesOverPrime.eq_of_liesOverPrime {A : ValuationSubring L} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hAp : A.LiesOverPrime p) (hAq : A.LiesOverPrime q) : p = q := by
  by_contra hne
  obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hne)
  have hpm : (p : A) ∈ IsLocalRing.maximalIdeal A := (coe_mem_nonunits_iff (A := A)).mp hAp
  have hqm : (q : A) ∈ IsLocalRing.maximalIdeal A := (coe_mem_nonunits_iff (A := A)).mp hAq
  have h1 : (u : A) * (p : A) + (v : A) * (q : A) ∈ IsLocalRing.maximalIdeal A :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hqm)
  have h2 : (u : A) * (p : A) + (v : A) * (q : A) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → A) huv
  rw [h2] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

end ValuationSubring
