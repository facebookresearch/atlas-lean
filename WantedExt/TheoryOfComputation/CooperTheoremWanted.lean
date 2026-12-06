/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cooper's theorem
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.CooperNormalization
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace Cslib.Logic.CooperWanted

/-- **Cooper's theorem.** Let `φ(x)` be a quantifier-free formula in negation normal
form over the integers whose atoms are linear inequalities
`i ≤ k * x + ∑ j, ks j * ys j` and divisibility literals
`↑d ∣ i + k * x + ∑ j, ks j * ys j` and their negations, with `d > 0`. Let `m` be
the positive least common multiple of the nonzero coefficients of `x` (`m = 1` if
there are none). The normalization of `φ` multiplies every atom in which `x`
occurs by `m / |k|`, scaling the divisor of a divisibility literal too, so that
the coefficient of `x` becomes `±m`; leaves atoms without `x` unchanged; replaces
`m * x` by `x`; and adjoins the conjunct `m ∣ x`. The normalization is normalized
(every coefficient of `x` in `{1, -1, 0}`), has positive divisors, and preserves
existential satisfiability: `∃ x : ℤ, φ(x)` holds if and only if
`∃ x : ℤ, φ.normalize(x)` holds. Moreover, for every normalized formula `ψ` with
positive divisors, letting `δ` be the least common multiple of the divisors of the
divisibility literals in which `x` occurs (`δ = 1` if there are none), `L` the set
of lower bounds `i - ∑ j, ks j * ys j` of the atoms
`i ≤ x + ∑ j, ks j * ys j`, and `ψ_{-∞}(j)` the formula `ψ` with each atom
`i ≤ x + ∑ j, ks j * ys j` replaced by `⊥`, each atom
`i ≤ -x + ∑ j, ks j * ys j` by `⊤`, and `x` replaced by `j` in the remaining atoms,
`∃ x : ℤ, ψ(x)` holds if and only if `ψ_{-∞}(j)` holds for some `j < δ` or
`ψ(l + j)` holds for some lower bound `l ∈ L` and some `j < δ`. Applied to
innermost quantifiers, this is Cooper's quantifier elimination procedure for
Presburger arithmetic. The theorem is due to D. C. Cooper (1972).
Source: T. Nipkow, "Linear quantifier elimination", _Journal of Automated
Reasoning_ 45(2):189–212, 2010, `https://www21.in.tum.de/~nipkow/pubs/jar10.pdf`,
Section 6.1 (atoms of linear integer arithmetic) and Section 6.4 (Cooper's theorem
and its implementation). -/
public theorem_wanted cooper_theorem {n : ℕ} (φ : CooperFormula n)
    (ys : Fin n → ℤ) (hdiv : φ.divisorsPos) :
    (φ.normalize.normalized ∧ φ.normalize.divisorsPos ∧
      ((∃ x : ℤ, φ.eval ys x) ↔ (∃ x : ℤ, φ.normalize.eval ys x)))
    ∧ ∀ (ψ : CooperFormula n) (ys' : Fin n → ℤ),
        ψ.normalized → ψ.divisorsPos →
        ((∃ x : ℤ, ψ.eval ys' x) ↔
          ((∃ j ∈ Finset.range ψ.delta, ψ.minusInf.eval ys' ↑j) ∨
            ∃ l ∈ ψ.lowerBounds ys', ∃ j ∈ Finset.range ψ.delta,
              ψ.eval ys' (l + ↑j)))

end Cslib.Logic.CooperWanted
