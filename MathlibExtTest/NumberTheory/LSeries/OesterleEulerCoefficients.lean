/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients`. -/

open MetaMathlibExt.OesterleFundamentalIdentity

namespace OesterleEulerCoefficientsTest

#check @lSeries_coeff_primePow_eq

/-- The coefficient at `p⁰ = 1` is `1`. -/
example {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) :
    g 1 = 1 := by
  have := lSeries_coeff_primePow_eq hg hprod hC2 Nat.prime_two 0
  simpa [eulerFactorCoeff] using this

/-- Combined with the vanishing of the coefficients at the powers of an inert prime, the Euler
factor there is `1` on `Re s > 1/2`. -/
example {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) (h0 : ∀ k, 1 ≤ k → g (p ^ k) = 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    eulerFactor α β α' β' p s = 1 :=
  (eulerFactor_eq_of_eulerFactorCoeff_eq_zero hp (hC2 p hp).2.2.1 (hC2 p hp).2.2.2).1
    (fun k hk => (lSeries_coeff_primePow_eq hg hprod hC2 hp k).symm.trans (h0 k hk)) s hs

end OesterleEulerCoefficientsTest
