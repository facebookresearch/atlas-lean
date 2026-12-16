/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import MathlibExt.NumberTheory.ConstantTermZeroDensity

/-!
# Generalized Motzkin numbers vanish modulo a prime with density one

If a prime divides a generalized central trinomial coefficient indexed below that prime,
the generalized Motzkin numbers vanish modulo the prime with natural density one. The proof
specializes the density theorem for constant terms of Laurent polynomial powers.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Generalized Motzkin numbers vanish modulo a prime with density one.** Let $a, b$ be integers
and let $p$ be a prime. If $p$ divides the generalized central trinomial coefficient
$T^{(a,b)}_r$ for some $r < p$, then the set of $n \in \mathbb{N}$ such that $p$ divides the
generalized Motzkin number $M^{(a,b)}_n$ has natural density $1$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3. -/
public theorem generalizedMotzkin_zero_density_one
    (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (hzero : ∃ r < p, centralTrinomial a b r ≡ 0 [ZMOD p]) :
    ({n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1
    := by
  let e := AddMonoidAlgebra.mapDomainRingEquiv ℤ
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ)).symm
  have hcoeff (F : LaurentPolynomial ℤ) : (e F).coeff 0 = F.coeff 0 := by
    simp [e]
  obtain ⟨r, _, hr⟩ := hzero
  have hP : ∃ n, (p : ℤ) ∣ (e (trinomialLaurent a b) ^ n).coeff 0 := by
    refine ⟨r, ?_⟩
    rw [← map_pow, hcoeff]
    exact Int.modEq_zero_iff_dvd.mp hr
  simpa only [← map_pow, ← map_mul, hcoeff, Int.modEq_zero_iff_dvd, generalizedMotzkin]
    using (constantTerm_zero_density_mod_prime hp (e (trinomialLaurent a b)) hP
      (e (1 - LaurentPolynomial.T 2))).1

end

end MetaMathlibExt
