/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity
public import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinNonzeroResidueDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
public import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry
public import MathlibExt.Combinatorics.Enumerative.RiordanNumber
public import MathlibExt.Data.Set.Density
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinSmallLastDigit
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinDigitPrimeMinusTwo
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinRecurrence
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinDigitPrimeMinusOne
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPRiordanZeroDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinZeroDensityOne
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPA005773ZeroDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityOne

namespace MetaMathlibExt

@[expose] public section

-- `centralTrinomial_recurrence` is proved in
-- `GeneralizedMotzkinCentralTrinomial`, publicly imported above.
-- `centralTrinomial_prime_minus_one_sq` is proved in
-- `GeneralizedMotzkinModP`, publicly imported above.
-- `generalizedMotzkin_digit_prime_minus_two` is proved in
-- `GeneralizedMotzkinDigitPrimeMinusTwo`, publicly imported above.

-- `a005717_zero_density` is proved in `A005717ZeroDensity`, publicly imported above.

/-- **Zero density formula for generalized Motzkin numbers modulo a prime.** Let $a, b$ be
integers and let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$. Write $T_r = T^{(a,b)}_r$ for
the generalized central trinomial coefficients and $M_n = M^{(a,b)}_n$ for the generalized Motzkin
numbers, and suppose that $T_r \not\equiv 0 \pmod p$ for every $r < p$. Let $A$ be the number of
$r < p - 2$ with $M_r \equiv 0 \pmod p$, let $B$ be the number of $m < p - 1$ with
$b T_m \equiv T_{p-1} T_{m+1} \pmod p$, and let $C$ be the number of $m < p - 1$ with
$b T_m \equiv T_{m+1} \pmod p$. Then the set of $n \in \mathbb{N}$ with $M_n \equiv 0 \pmod p$ has
natural density
$$D_0 = \frac{A}{p} + \frac{2B}{(p-1)(p+1)} + \frac{2C}{(p-1)p(p+1)}.$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3. The hypothesis $a \not\equiv 0 \pmod p$ is implicit in
the paper, which cancels $2a^2$. -/
public theorem_wanted generalizedMotzkin_zero_density_formula
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    let D₀ :=
      ((((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡
            centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    ({n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀

end

end MetaMathlibExt
