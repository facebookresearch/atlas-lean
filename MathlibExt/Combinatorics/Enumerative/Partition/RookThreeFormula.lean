/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Enumerative.Partition.RookThreeStep
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Quasi-polynomial for the max-rook partition count of rank three

For $n=3m+a>9$ with $0\le a\le 2$, the number of partitions of $n$ with max-rook number three
is a quadratic in $m$ whose coefficients depend on $a$. The three quadratics give a common
leading term: $R_3(n) \sim \frac{2}{3}n^2$ as $n$ tends to infinity.

## References

* N. Guru Sharan, *Rook Decomposition of the Partition Function*, Journal of Integer
  Sequences 29 (2026), Article 26.2.6, pp. 1–24, Theorem 6, first part, equation (28), p. 15;
  Theorem 2, equation (13), p. 8, supplies the generating function. Corollary 7, p. 17, gives
  the asymptotic equivalence.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Sharan/sharan2.pdf
-/

namespace MetaMathlibExt

/-- **Quasi-polynomial formula for partitions with max-rook number 3.** Let $R_3(n)$ be the number
of partitions of $n$ with max-rook number $3$. For every natural number $m$ and every
$a \in \{0, 1, 2\}$ with $3m + a > 9$, $R_3(3m + a)$ equals $6m^2 - 15m + 7$, $6m^2 - 11m + 2$
or $6m^2 - 7m - 1$ according as $a = 0$, $a = 1$ or $a = 2$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 6, first part
(`jis-2026-26.2.6-thm-6`). -/
public theorem maxRookPartitionCount_three_formula (m : ℕ) (a : Fin 3)
    (h : 9 < 3 * m + (a : ℕ)) :
    (maxRookPartitionCount 3 (3 * m + (a : ℕ)) : ℤ) =
      6 * (m : ℤ) ^ 2 + ![-15, -11, -7] a * m + ![7, 2, -1] a := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : 9 < 3 * m + (a : ℕ)
    · have hstep := maxRookPartitionCount_three_add_three (3 * m + (a : ℕ)) hm
      have hprev := ih hm
      rw [show 3 * (m + 1) + (a : ℕ) = (3 * m + (a : ℕ)) + 3 by omega, Nat.cast_succ]
      push_cast at hstep
      fin_cases a
      all_goals
        norm_num at hstep hprev ⊢
        linear_combination hstep + hprev
    · obtain ⟨h10, h11, h12⟩ := maxRookPartitionCount_three_initial
      have hb : m = 2 ∨ m = 3 := by omega
      rcases hb with rfl | rfl
      · have ha : a = 1 ∨ a = 2 := by
          have hv : (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
          exact hv.imp (fun h₁ => Fin.ext h₁) (fun h₂ => Fin.ext h₂)
        rcases ha with rfl | rfl
        · exact h10
        · exact h11
      · have ha : a = 0 := Fin.ext (by omega)
        subst a
        exact h12

/-- **Asymptotic growth of $R_3(n)$.** Let $R_3(n)$ be the number of partitions of $n$ with
max-rook number $3$. Then $R_3(n) \sim \frac{2}{3} n^2$ as $n \to \infty$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Corollary 7
(`jis-2026-26.2.6-cor-7`). -/
public theorem maxRookPartitionCount_three_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (maxRookPartitionCount 3 n : ℝ))
      (fun n => 2 / 3 * (n : ℝ) ^ 2) := by
  have hlinear : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (maxRookPartitionCount 3 n : ℝ) - 2 / 3 * (n : ℝ) ^ 2)
      (fun n : ℕ => (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 20 ?_
    filter_upwards [Filter.eventually_gt_atTop (9 : ℕ)] with n hn
    let m := n / 3
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, 3 * m + (a : ℕ) = n :=
      ⟨⟨n % 3, Nat.mod_lt _ (by decide)⟩, Nat.div_add_mod n 3⟩
    have hcount := maxRookPartitionCount_three_formula m a (ha.symm ▸ hn)
    rw [ha] at hcount
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 3
    have hma : 3 * (m : ℝ) + ((a : ℕ) : ℝ) = n := by exact_mod_cast ha
    change |(maxRookPartitionCount 3 n : ℝ) - 2 / 3 * (n : ℝ) ^ 2| ≤ 20 * ‖(n : ℝ)‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n), abs_le]
    -- The quadratic terms cancel in each residue class, leaving a linear error.
    fin_cases a <;> norm_num at hcount hma
    all_goals
      have hcount' := congrArg (fun z : ℤ => (z : ℝ)) hcount
      push_cast at hcount'
      rw [hcount', ← hma]
      constructor <;> nlinarith
  have hquad : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun n => (n : ℝ) ^ 2) := by
    simpa only [Function.comp_def, pow_one] using
      (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 1 < 2 by decide)).comp_tendsto
        tendsto_natCast_atTop_atTop
  exact (hlinear.trans_isLittleO hquad).const_mul_right (by norm_num : (2 / 3 : ℝ) ≠ 0)

end MetaMathlibExt
