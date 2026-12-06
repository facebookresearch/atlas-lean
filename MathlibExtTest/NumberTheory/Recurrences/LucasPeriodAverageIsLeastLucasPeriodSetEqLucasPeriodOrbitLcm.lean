/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm

/-!
# Tests for least multiples in `S(U)` and the orbit lcm

Specializations of `MetaMathlibExt.isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm` to
two Lucas parameter pairs (`P = 5, Q = 2` and `P = 4, Q = 3`), keeping `n`, `c` and
the closing and least-element hypotheses abstract.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.8.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm

/-- Test parameters with `P - Q - 1 = 2 ≠ 0`. -/
private def testParams_ne : MetaMathlibExt.LucasSequenceParams := ⟨5, 2, by decide⟩

/-- Test parameters with `P - Q - 1 = 0` and `Q - 1 = 2`. -/
private def testParams_eq : MetaMathlibExt.LucasSequenceParams := ⟨4, 3, by decide⟩

/-- Part A on `P = 5, Q = 2`. -/
theorem orbitLcm_isLeast_ne (n : ℕ) (hn : 0 < n)
    (h : ∃ k, MetaMathlibExt.LucasPeriodOrbitCloses testParams_ne n k) :
    IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams_ne}
      (MetaMathlibExt.lucasPeriodOrbitLcm testParams_ne n) :=
  (MetaMathlibExt.isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_ne n hn).1 h

/-- Part A on `P = 4, Q = 3`. -/
theorem orbitLcm_isLeast_eq (n : ℕ) (hn : 0 < n)
    (h : ∃ k, MetaMathlibExt.LucasPeriodOrbitCloses testParams_eq n k) :
    IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams_eq}
      (MetaMathlibExt.lucasPeriodOrbitLcm testParams_eq n) :=
  (MetaMathlibExt.isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_eq n hn).1 h

/-- Part B, first case, on `P = 5, Q = 2` with odd `c`. -/
theorem avg_of_coprime_ne (n c : ℕ) (hn : 0 < n)
    (hc : IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams_ne} c)
    (hcop : IsCoprime (c : ℤ) 2) :
    IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasAverageSet testParams_ne} c ∧
      MetaMathlibExt.lucasAllAveragesIntegral testParams_ne c := by
  have heq : testParams_ne.p - testParams_ne.q - 1 = 2 := by decide
  have hab : testParams_ne.p - testParams_ne.q - 1 ≠ 0 := by
    rw [heq]
    decide
  have hcop' : IsCoprime (c : ℤ) (testParams_ne.p - testParams_ne.q - 1) := by
    rw [heq]
    exact hcop
  exact (MetaMathlibExt.isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_ne n hn).2 c hc
    (Or.inl ⟨hab, hcop'⟩)

/-- Part B, second case, on `P = 4, Q = 3` with odd `c`. -/
theorem avg_of_coprime_eq (n c : ℕ) (hn : 0 < n)
    (hc : IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasPeriodSet testParams_eq} c)
    (hcop : IsCoprime (c : ℤ) 2) :
    IsLeast {x | n ∣ x ∧ x ∈ MetaMathlibExt.lucasAverageSet testParams_eq} c ∧
      MetaMathlibExt.lucasAllAveragesIntegral testParams_eq c := by
  have heq : testParams_eq.p - testParams_eq.q - 1 = 0 := by decide
  have heq2 : testParams_eq.q - 1 = 2 := by decide
  have hcop' : IsCoprime (c : ℤ) (testParams_eq.q - 1) := by
    rw [heq2]
    exact hcop
  exact (MetaMathlibExt.isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm testParams_eq n hn).2 c hc
    (Or.inr ⟨heq, hcop'⟩)

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
