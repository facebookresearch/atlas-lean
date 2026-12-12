/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Granville's polynomial Lucas recursion

## References

* A. Granville, *Binomial coefficients modulo prime powers*, §6, manuscript pp. 14–15.
-/

open Finset

namespace Polynomial

private lemma coeff_split {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (n m : ℕ) :
    (f ^ n).coeff m = ∑ t ∈ range (m / p + 1),
      (f ^ (n / p)).coeff t * (f ^ (n % p)).coeff (m - p*t) := by
  have hp := (Fact.out : p.Prime).pos
  have hF : expand (ZMod p) p f = f ^ p := by simpa using map_frobenius_expand p f
  have he : f ^ n = expand (ZMod p) p (f ^ (n / p)) * f ^ (n % p) := by
    rw [map_pow, hF, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [he, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_expand hp, ite_mul, zero_mul, ← sum_filter]
  symm
  apply sum_bij (fun t _ => p*t)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp (mem_range_succ_iff.mp ht)),
      dvd_mul_right _ _⟩
  · intro t _ s _ heq; exact Nat.eq_of_mul_eq_mul_left hp heq
  · intro s hs
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hs
    refine ⟨s / p, mem_range_succ_iff.mpr (Nat.div_le_div_right (mem_range_succ_iff.mp h₁)),
      Nat.mul_div_cancel' h₂⟩
  · intro t _; simp [Nat.mul_div_cancel_left _ hp]

/-- **Lucas recursion for polynomial coefficients.** For an integer polynomial $f$, a prime $p$,
and nonnegative integers $m,n$, the coefficient of $X^m$ in $f^n$ is congruent modulo $p$
to the sum over $pt+r=m$ of the coefficient of $X^t$ in $f^{\lfloor n/p\rfloor}$ times
the coefficient of $X^r$ in $f^{n\bmod p}$.

Source: A. Granville, [*Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville-ocr.pdf), §6, pp. 14–15. -/
public theorem coeff_pow_modEq_lucas (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    (f ^ n).coeff m ≡ ∑ t ∈ range (m / p + 1),
      (f ^ (n / p)).coeff t * (f ^ (n % p)).coeff (m - p*t) [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa only [← Polynomial.map_pow, coeff_map, eq_intCast, Int.cast_sum, Int.cast_mul] using
    coeff_split (f.map (Int.castRingHom (ZMod p))) n m

end Polynomial
