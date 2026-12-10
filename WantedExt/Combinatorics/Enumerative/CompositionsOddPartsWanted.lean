/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The roots-of-unity partial fraction identity and both identities of Lemma 9 are proved in
`MathlibExt.Combinatorics.Enumerative.CompositionsOddParts`, which this module re-exports.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.Enumerative.BoundedCompositionParity
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.CompositionIndexSets
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.NStepFibonacciSequence
public import MathlibExt.NumberTheory.NStepLucasSequence
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCompositionCountModOddEq
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsCyclicCompositionCountModEqSumLogSeriesMod

namespace MetaMathlibExt

@[expose] public section

/-!
## Compositions with a congruence condition on the number of parts

Following Bowman, a multiset of positive integers is given by its multiplicity function
`μ : ℕ → ℕ` (the paper's `ℕ_[μ]`; a set `A` is `setMultiplicity A`, the paper's indicator
`i(A; ·)`). A composition with parts in `ℕ_[μ]` is a composition in which each part `a` carries
one of `μ a` colors. -/

/-- `b(ℕ; 4) = 2³ = 8` compositions of `4`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem compositionCountMod_univ_one_zero_four :
    compositionCountMod (setMultiplicity Set.univ) 1 0 4 = 8 := by
  decide

/-- `b(ℕ, 2, 1; 4) = 4`: the compositions `4, 2+1+1, 1+2+1, 1+1+2` have an odd number of parts.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem compositionCountMod_univ_two_one_four :
    compositionCountMod (setMultiplicity Set.univ) 2 1 4 = 4 := by
  decide

/-- The residue is read modulo `m`: `b(ℕ, 2, 3; 4) = b(ℕ, 2, 1; 4) = 4` since `3 ≡ 1 (mod 2)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem compositionCountMod_univ_two_three_four :
    compositionCountMod (setMultiplicity Set.univ) 2 3 4 = 4 := by
  decide

/-- `c(ℕ; 3) = 2³ - 1 = 7` circular compositions of `3`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem circularCompositionCountMod_univ_one_zero_three :
    circularCompositionCountMod (setMultiplicity Set.univ) 1 0 3 = 7 := by
  decide

/-- `c(O, 2, 0; 4) = 5`: the circular odd-part compositions of `4` with an even number of
parts are the four rotations of `1+3` and the single `1+1+1+1`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.5 (`jis-2024-24.3.6-thm-13`). -/
public theorem circularCompositionCountMod_odd_two_zero_four :
    circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 4 = 5 := by
  decide

/-- `d(ℕ; 4) = 5` cyclic compositions of `4`: `4, 3+1, 2+2, 2+1+1, 1+1+1+1`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem cyclicCompositionCountMod_univ_one_zero_four :
    cyclicCompositionCountMod (setMultiplicity Set.univ) 1 0 4 = 5 := by
  decide

/-- There are `6` cyclic `ν`-color compositions of `3` (`ν(a) = a` colors for a part `a`):
`3₁, 3₂, 3₃, 2₁+1₁, 2₂+1₁, 1₁+1₁+1₁`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 5.3 (`jis-2024-24.3.6-thm-22`). -/
public theorem cyclicCompositionCountMod_id_one_zero_three :
    cyclicCompositionCountMod id 1 0 3 = 6 := by
  decide

/-- Corollary 6 (cyclic part), coefficient of `xⁿ` in
`h^A_{2,0} = (1/2)∑_{k ≥ 1} (φ(k)/k) log (1/(1 - j^A(x^k)²))
  + (1/2)∑_{r ≥ 1} (φ(2r)/(2r)) log ((1 + j^A(x^{2r}))/(1 - j^A(x^{2r})))` and
`h^A_{2,1} = (1/2)∑_{r ≥ 0} (φ(2r+1)/(2r+1)) log ((1 + j^A(x^{2r+1}))/(1 - j^A(x^{2r+1})))`,
writing `log (1/(1 - y²)) = 2 L_{2,0}(y)` and `log ((1 + y)/(1 - y)) = 2 L_{2,1}(y)` and
extracting the `xⁿ` coefficient of a series in `x^k` as in
`cyclicCompositionCountMod_eq_sum_logSeriesMod`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Corollary 6 (`jis-2024-24.3.6-cor-6`). -/
public theorem_wanted cyclicCompositionCountMod_two_eq_sum (A : Set ℕ)
    [DecidablePred (· ∈ A)] (n : ℕ) :
    (cyclicCompositionCountMod (setMultiplicity A) 2 0 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 0).subst (partSeries (setMultiplicity A))))
          + (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Even, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A)))) ∧
      (cyclicCompositionCountMod (setMultiplicity A) 2 1 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Odd, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A))))

/-- Theorem 17: for `m ≥ 1`, `0 ≤ q < m` and `n ≥ 1`, with `ν(a) = a` colors for a part `a`
(the multiset `ℕ_[ν]`) and `T(m, n, q) = {k : k ≡ n - q (mod m), 0 ≤ k ≤ n - 1}`:
`b(ℕ_[ν], m, q; n) = b(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} C(2n-k-1, k)` and
`c(ℕ_[ν], m, q; n) = c(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} (2n/(2n-k)) C(2n-k, k)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 17 (`jis-2024-24.3.6-thm-17`). -/
public theorem_wanted compositionCountMod_id_eq {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (compositionCountMod id m q n
        = compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      compositionCountMod id m q n
        = ∑ᶠ k ∈ compositionIndexSet m n q, (2 * n - k - 1).choose k) ∧
    (circularCompositionCountMod id m q n
        = circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      (circularCompositionCountMod id m q n : ℚ)
        = ∑ᶠ k ∈ compositionIndexSet m n q,
            ((2 * n : ℚ) / (2 * n - k : ℕ)) * ((2 * n - k).choose k : ℚ))

/-- Theorem 22: for `n ≥ 1`, with `n_O` the greatest odd divisor of `n` and
`d*(n) = 2 d(O; 2n) - d(ℕ_[ν]; n)` (the paper's identification of the coefficients of
`h*(x)`), `d*(n) = d(O; n_O) = (1/n_O)∑_{k ∣ n_O} φ(k) L_{n_O/k}` (`L` the Lucas numbers).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 22 (`jis-2024-24.3.6-thm-22`). -/
public theorem_wanted cyclicCompositionCount_dual_defect_eq {n : ℕ} (hn : 0 < n) :
    (2 * cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n)
        - cyclicCompositionCountMod id 1 0 n : ℤ)
        = cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0
            (n / 2 ^ n.factorization 2) ∧
      (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (n / 2 ^ n.factorization 2)
          : ℚ)
        = (1 / (n / 2 ^ n.factorization 2 : ℕ) : ℚ)
          * ∑ k ∈ (n / 2 ^ n.factorization 2).divisors,
              (Nat.totient k : ℚ) * lucasNumber ((n / 2 ^ n.factorization 2) / k)

end

end MetaMathlibExt
