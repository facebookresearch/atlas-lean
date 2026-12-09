/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BinomidIndex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.BinomidIndexAdd
import MathlibExt.NumberTheory.BinomidIndexBinomidUpperAverageEqISup

/-!
# The Average Condition gives eventually periodic lex-minimal extensions

A binomid index satisfying the Average Condition has an eventual partial-sum relation.
This relation implies lex-minimality and eventual periodicity.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Theorem 1
(`integers-2024-A53-thm-1`).
-/

namespace MetaMathlibExt.IsBinomidIndex

private theorem exists_sum_period {η : ℕ → ℕ} (hη : IsBinomidIndex η)
    (hac : BinomidAverageCondition η) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      ∑ i ∈ Finset.range (n + p), η i =
        (∑ i ∈ Finset.range n, η i) + ∑ i ∈ Finset.range p, η i := by
  classical
  obtain ⟨p, hp, havg⟩ := hac
  have hp0 : 0 < p := by omega
  let s (n : ℕ) := ∑ i ∈ Finset.range n, η i
  have hbound (n : ℕ) : p * s n ≤ n * s p := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [s]
    have hle : ((binomidAverage η n : ℝ) : EReal) ≤
        ((binomidAverage η p : ℝ) : EReal) := by
      rw [← havg, hη.binomidUpperAverage_eq_iSup]
      exact le_iSup_of_le n (le_iSup_of_le (by omega : 1 ≤ n) le_rfl)
    have hrat : binomidAverage η n ≤ binomidAverage η p :=
      Rat.cast_le.mp (EReal.coe_le_coe_iff.mp hle)
    simpa only [Nat.mul_comm] using (binomidAverage_le_iff hn hp0).mp hrat
  have hsuper (n : ℕ) : s n + s p ≤ s (n + p) := by
    dsimp [s]
    rw [← Finset.sum_range_add_sum_Ico η (Nat.le_add_right n p)]
    exact Nat.add_le_add_left (by simpa using hη p (n + p) (by omega)) _
  let d (n : ℕ) := n * s p - p * s n
  have hd (n : ℕ) : d n + p * s n = n * s p := Nat.sub_add_cancel (hbound n)
  have hstep (n : ℕ) : d (n + p) ≤ d n := by
    have h := Nat.mul_le_mul_left p (hsuper n)
    have hn := hd n
    have hnp := hd (n + p)
    nlinarith
  have hstab (r : Fin p) : ∃ N, ∀ k, N ≤ k →
      d (r.val + N * p) = d (r.val + k * p) := by
    apply WellFoundedLT.antitone_chain_condition
    apply antitone_nat_of_succ_le
    intro k
    simpa [Nat.add_mul, Nat.add_assoc] using hstep (r.val + k * p)
  choose q hq using hstab
  let Q := Finset.univ.sup q
  refine ⟨Q * p, p, hp0, fun n hn => ?_⟩
  let r : Fin p := ⟨n % p, Nat.mod_lt n hp0⟩
  have hQ : Q ≤ n / p := (Nat.le_div_iff_mul_le hp0).mpr hn
  have hqle : q r ≤ n / p := (Finset.le_sup (f := q) (Finset.mem_univ r)).trans hQ
  have hrep : r.val + n / p * p = n := by
    simpa [r, Nat.mul_comm] using Nat.mod_add_div n p
  have hnext : r.val + (n / p + 1) * p = n + p := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hrep]
  have heq : d n = d (n + p) := by
    simpa only [hrep, hnext] using (hq r (n / p) hqle).symm.trans
      (hq r (n / p + 1) (by omega))
  have hn' := hd n
  have hnp := hd (n + p)
  change s (n + p) = s n + s p
  nlinarith

/-- **The Average Condition gives eventually periodic lex-minimal extensions.** If an
infinite binomid index $e = (e_1, e_2, \dots)$ satisfies the Average Condition, then $e$ is
a lex-minimal extension, that is, the lex-minimal extension of $(e_1, \dots, e_m)$ for some
$m \ge 0$, and $e$ is eventually periodic: there are $N$ and $p \ge 1$ such that
$e_{n+p} = e_n$ for all $n \ge N$.

Source: Caalim and Tanaka, *Lexicographically Minimal Extension of a Finite
Binomid Index*, INTEGERS 24 (2024), Article A53, Theorem 1
(`integers-2024-A53-thm-1`). -/
public theorem isLexMinimalExtension_and_eventually_periodic
    {η : ℕ → ℕ} (hη : IsBinomidIndex η) (hac : BinomidAverageCondition η) :
    IsLexMinimalExtension η ∧ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → η (n + p) = η n := by
  obtain ⟨N, p, hp, hsum⟩ := exists_sum_period hη hac
  refine ⟨⟨N + p, isLexMinimalExtensionOf_of_sum_period hη hp hsum⟩, N, p, hp, ?_⟩
  intro n hn
  have h₀ := hsum n hn
  have h₁ := hsum (n + 1) (by omega)
  rw [Nat.add_right_comm n 1 p, Finset.sum_range_succ,
    Finset.sum_range_succ, h₀] at h₁
  omega

end MetaMathlibExt.IsBinomidIndex
