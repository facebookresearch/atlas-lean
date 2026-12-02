/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum

/-!
# Sign changes and nondivisibility of Lucas sequences

Negating $P$ changes signs, not absolute values. For integer parameters with $P,Q \ne 0$
and $P^2-4Q>0$, the fundamental Lucas term $U_n$ does not divide any earlier positive-index
term if $n\ge 3$. This is the nondivisibility formulation of the rank-of-appearance result;
no coprimality of $P$ and $Q$ is needed.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25 (2025),
  Article A107, pp. 1–32, Theorem 2.1 (p. 3), Proposition 2.3 (vii)–(viii) (p. 4),
  Lemma 2.9 (p. 5), and Corollary 2.10 (p. 6).
  https://math.colgate.edu/~integers/z107/z107.pdf
-/

namespace MetaMathlibExt

/-- **Lucas sequences under negation of the first parameter.** For integers $P$ and $Q \ne 0$ and
every natural number $n$, the Lucas sequences $U$ and $V$ satisfy
$U_n(-P, Q) = (-1)^{n+1} U_n(P, Q)$ and $V_n(-P, Q) = (-1)^n V_n(P, Q)$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Proposition 2.3 (vii), (viii)
(`integers-2025-A107-prop-2-3`). -/
public theorem lucasU_lucasV_neg_p
    (L : LucasSequenceParams) (n : ℕ) :
    lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ n = (-1) ^ (n + 1) * lucasU L n ∧
      lucasV ⟨-L.p, L.q, L.q_ne_zero⟩ n = (-1) ^ n * lucasV L n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU, lucasV]
  | one => simp [lucasU, lucasV]
  | more n ih₀ ih₁ =>
    constructor
    · rw [lucasU_add_two, lucasU_add_two, ih₀.1, ih₁.1]
      simp only [pow_add]
      ring
    · rw [lucasV, lucasV, ih₀.2, ih₁.2]
      simp only [pow_add]
      ring

/-- **$U_n$ divides none of $U_1, \dots, U_{n-1}$.** Let $P$ and $Q$ be integers with $P \ne 0$,
$Q \ne 0$ and $D = P^2 - 4Q > 0$, and let $U_n$ be the Lucas sequence $U(P, Q)$. Then for every
$n \ge 3$ and every $k$ with $0 < k < n$, $U_n$ does not divide $U_k$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Corollary 2.10 (`integers-2025-A107-cor-2-10`). -/
public theorem not_lucasU_dvd_lucasU_of_lt
    (L : LucasSequenceParams) (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q)
    (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    ¬ lucasU L n ∣ lucasU L k := by
  have positiveCase (M : LucasSequenceParams) (hp : 0 < M.p) (hd : 0 < M.p ^ 2 - 4 * M.q) :
      ¬ lucasU M n ∣ lucasU M k := by
    have h₁ : lucasU M 1 = 1 := by
      simpa using lucasU_eq_sum_choose M (r := 1) (by decide)
    have h₂ : lucasU M 2 = M.p := by
      simpa using lucasU_eq_sum_choose M (r := 2) (by decide)
    have growth : (∀ j : ℕ, 0 < lucasU M (j + 1)) ∧
        (∀ j : ℕ, lucasU M (j + 2) < lucasU M (j + 3)) := by
      by_cases hq : M.q < 0
      · have step (j : ℕ) (ha : 0 < lucasU M (j + 1)) (hb : 0 < lucasU M (j + 2)) :
            lucasU M (j + 2) < lucasU M (j + 3) := by
          nlinarith only [lucasU_add_two M (j + 1), mul_neg_of_neg_of_pos hq ha,
            mul_nonneg (show 0 ≤ M.p - 1 by omega) hb.le]
        have pos (j : ℕ) : 0 < lucasU M (j + 1) ∧ 0 < lucasU M (j + 2) := by
          induction j with
          | zero => simp [h₁, h₂, hp]
          | succ j ih => exact ⟨ih.2, ih.2.trans (step j ih.1 ih.2)⟩
        exact ⟨fun j => (pos j).1, fun j => step j (pos j).1 (pos j).2⟩
      · have hq' : 0 < M.q := lt_of_le_of_ne (le_of_not_gt hq) M.q_ne_zero.symm
        have hp₃ : 3 ≤ M.p := by
          by_contra! h
          have hcases : M.p = 1 ∨ M.p = 2 := by omega
          rcases hcases with h | h <;> rw [h] at hd <;> norm_num at hd <;> omega
        -- The recurrence preserves the lower bound U_{j+2} ≥ (P/2) U_{j+1}.
        have bounds (j : ℕ) : 0 < lucasU M (j + 1) ∧ 0 < lucasU M (j + 2) ∧
            M.p * lucasU M (j + 1) ≤ 2 * lucasU M (j + 2) := by
          induction j with
          | zero => simp [h₁, h₂, hp]
          | succ j ih =>
            have h : M.p * lucasU M (j + 2) < 2 * lucasU M (j + 3) := by
              nlinarith only [lucasU_add_two M (j + 1),
                mul_le_mul_of_nonneg_left ih.2.2 hp.le, mul_pos hd ih.1]
            have hNext : 0 < lucasU M (j + 3) := by
              have hprod : 0 < M.p * lucasU M (j + 2) := mul_pos hp ih.2.1
              omega
            exact ⟨ih.2.1, hNext, h.le⟩
        refine ⟨fun j => (bounds j).1, fun j => ?_⟩
        nlinarith only [(bounds (j + 1)).2.2, (bounds j).2.1,
          mul_nonneg (show 0 ≤ M.p - 3 by omega) (bounds j).2.1.le]
    have hmono : StrictMono (fun j : ℕ => lucasU M (j + 2)) :=
      strictMono_nat_of_lt_succ growth.2
    have hn' : lucasU M 2 < lucasU M n := by
      simpa only [zero_add, Nat.sub_add_cancel (show 2 ≤ n by omega)] using
        hmono (show 0 < n - 2 by omega)
    have hk : 0 < lucasU M k := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using growth.1 (k - 1)
    have hkn' : lucasU M k < lucasU M n := by
      by_cases h : k = 1
      · rw [h, h₁]
        exact (show 1 ≤ lucasU M 2 by rw [h₂]; omega).trans_lt hn'
      · simpa only [Nat.sub_add_cancel (show 2 ≤ k by omega),
          Nat.sub_add_cancel (show 2 ≤ n by omega)] using hmono (show k - 2 < n - 2 by omega)
    exact fun h => (not_le_of_gt hkn') (Int.le_of_dvd hk h)
  by_cases hp : 0 < L.p
  · exact positiveCase L hp hD
  · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hp' : 0 < M.p := by change 0 < -L.p; omega
    have hd' : 0 < M.p ^ 2 - 4 * M.q := by
      change 0 < (-L.p) ^ 2 - 4 * L.q
      simpa only [neg_sq] using hD
    have habs (j : ℕ) : (lucasU M j).natAbs = (lucasU L j).natAbs := by
      change (lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ j).natAbs = _
      rw [(lucasU_lucasV_neg_p L j).1]
      simp [Int.natAbs_mul]
    intro h
    apply positiveCase M hp' hd'
    exact Int.natAbs_dvd_natAbs.mp (by simpa only [habs] using Int.natAbs_dvd_natAbs.mpr h)

end MetaMathlibExt
