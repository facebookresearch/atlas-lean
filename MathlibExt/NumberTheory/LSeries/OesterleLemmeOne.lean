/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleOneSplitPrime
public import MathlibExt.NumberTheory.LSeries.OesterleSplitPrimeLowerBound
public import MathlibExt.NumberTheory.LSeries.OesterleLargestPrimeDivisor
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsCoefficients

/-!
# Split primes below Oesterlé's parameter `U` (Oesterlé's Lemme 1)

Let `D = -d` be a fundamental imaginary quadratic discriminant with `d > 4`, `h = h(D)` and
`U = (√d/2)^{1/m}` Oesterlé's parameter (`MetaMathlibExt.OesterleFundamentalIdentity.oesterleU`).
Then at most one prime `p ≤ U` splits in `ℚ(√D)`, every split prime is at least `(d/4)^{1/h}`, and
the largest prime divisor of `d` is at least `U`.

The first part uses the identification (1.3.2) of the reduced-forms coefficients with the Dirichlet
coefficients of `ζ_K(s)/ζ(2s)` (`MetaMathlibExt.reducedFormsCoeffs_eq_nu`).

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.oesterle_lemme_one`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

-- The coefficient `b_0` of the series of reduced forms is `0 = ν_D(0)`: a positive definite form
-- does not vanish off the origin.
private lemma reducedFormsCoeffs_zero {D : ℤ} (hD0 : D < 0) :
    reducedFormsCoeffs (reducedFormsOfDiscriminant D) 0 = (AbsMoebiusKronecker.nu D 0 : ℝ) := by
  rw [ArithmeticFunction.map_zero, Int.cast_zero, reducedFormsCoeffs, reducedFormsFirstCoeffs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
  have ha : 0 < q.1 := hr.1
  rw [discrim] at hdisc
  have : IsEmpty {p : ℤ × ℤ //
      0 < p.2 ∧ IsCoprime p.1 p.2 ∧ binaryFormValue q p.1 p.2 = ((0 : ℕ) : ℤ)} :=
    ⟨fun ⟨⟨m, k⟩, hk, _, hv⟩ => by
      simp only [binaryFormValue, Nat.cast_zero] at hv
      have h4 : 4 * q.1 * (q.1 * m ^ 2 + q.2.1 * m * k + q.2.2 * k ^ 2) =
          (2 * q.1 * m + q.2.1 * k) ^ 2 + (4 * q.1 * q.2.2 - q.2.1 ^ 2) * k ^ 2 := by ring
      rw [hv, mul_zero] at h4
      nlinarith [sq_nonneg (2 * q.1 * m + q.2.1 * k), mul_pos hk hk]⟩
  rw [Nat.card_of_isEmpty]
  simp [ha.ne']

/-- **Split primes below Oesterlé's parameter (Oesterlé's Lemme 1).** Let `D = -d` be a
fundamental imaginary quadratic discriminant with `d > 4`, let `χ(n) = (D/n)` be the Kronecker
symbol, `h = h(D)` the Gauss class number and `U = (√d/2)^{1/m}` Oesterlé's parameter
(`oesterleU d h`). Then:
1. there is at most one prime `p ≤ U` with `χ(p) = 1`, that is, split in `K = ℚ(√D)`;
2. every prime `p` with `χ(p) = 1` satisfies `p ≥ (d/4)^{1/h}`;
3. the largest prime divisor of `d` is at least `U`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, Lemme 1 and its proof (p. 318). -/
theorem oesterle_lemme_one {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs) :
    (∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D) →
        (q : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D) →
        kroneckerSym D p = 1 → kroneckerSym D q = 1 → p = q) ∧
      (∀ p : ℕ, p.Prime → kroneckerSym D p = 1 →
        ((D.natAbs : ℝ) / 4) ^ (1 / (gaussClassNumber D : ℝ)) ≤ p) ∧
      oesterleU D.natAbs (gaussClassNumber D) ≤ (D.natAbs.primeFactors.sup id : ℕ) := by
  -- Oesterlé's identity (1.3.2) for the small coefficients
  have hB : ∀ n : ℕ, (n : ℝ) ≤ √(D.natAbs : ℝ) / 2 →
      reducedFormsCoeffs (reducedFormsOfDiscriminant D) n = (AbsMoebiusKronecker.nu D n : ℝ) :=
    fun n _ => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact reducedFormsCoeffs_zero hD.1
      · exact reducedFormsCoeffs_eq_nu hD.2 (by have := hD.1; omega) hn
  exact ⟨fun _ _ hp hq hpU hqU hχp hχq =>
      eq_of_kroneckerSym_eq_one_of_le_oesterleU hD hd hB hp hq hpU hqU hχp hχq,
    fun _ hp hχ => natAbs_div_four_rpow_inv_gaussClassNumber_le hD.1
      (ImaginaryQuadraticDiscriminant.isFundamentalImaginaryQuadraticDiscriminant_isImaginary hD).2
      hp hχ,
    oesterleU_le_sup_primeFactors hD hd⟩

end OesterleFundamentalIdentity
end MetaMathlibExt
