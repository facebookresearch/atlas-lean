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
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# Sign changes and nondivisibility of Lucas sequences

Negating $P$ changes signs, not absolute values. When $P,Q \ne 0$ and $D = P^2-4Q > 0$,
$|U_n|$ increases strictly from $n=2$ and $|V_n|$ from $n=1$. If moreover $P>0$, then
$U_n>0$ for $n\ge 1$ and $V_n>0$ for $n\ge 0$. Under the same discriminant and nonzero
conditions, $|U_3|\ge 3$ unless $(|P|,Q)=(1,-1)$.

For integer parameters with $P,Q \ne 0$
and $P^2-4Q>0$, the fundamental Lucas term $U_n$ does not divide any earlier positive-index
term if $n\ge 3$. This is the nondivisibility formulation of the rank-of-appearance result;
no coprimality of $P$ and $Q$ is needed.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25 (2025),
  Article A107, pp. 1–32, Theorem 2.1 (p. 3), Proposition 2.3 (vii)–(viii) (p. 4),
  Lemma 2.9 (pp. 5–6), and Corollary 2.10 (p. 6).
  https://math.colgate.edu/~integers/z107/z107.pdf
* P. Hilton, J. Pedersen and L. Somer, *On Lucasian Numbers*, The Fibonacci Quarterly 35
  (1997), pp. 43–47, Lemma 3, and F. Luca and L. Somer, *Lucas Sequences for Which
  $4 \mid \phi(|u_n|)$ for Almost All $n$*, The Fibonacci Quarterly 44 (2006),
  pp. 249–263, Lemma 2.8, are cited for Lemma 2.9. The proof here uses recurrence bounds.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
  (lucasV_eq_two_mul_lucasU_add_one_sub)

private theorem lucasU_two (L : LucasSequenceParams) : lucasU L 2 = L.p := by
  rw [lucasU_add_two L 0, lucasU_zero, lucasU_one, mul_one, mul_zero, sub_zero]

private theorem lucasV_zero (L : LucasSequenceParams) : lucasV L 0 = 2 := by
  rw [lucasV_eq_two_mul_lucasU_add_one_sub, lucasU_one, lucasU_zero, mul_one, mul_zero, sub_zero]

private theorem lucasV_one (L : LucasSequenceParams) : lucasV L 1 = L.p := by
  rw [lucasV_eq_two_mul_lucasU_add_one_sub, lucasU_two, lucasU_one]
  ring

private theorem lucasV_add_two (L : LucasSequenceParams) (n : ℕ) :
    lucasV L (n + 2) = L.p * lucasV L (n + 1) - L.q * lucasV L n := by
  simp only [lucasV_eq_two_mul_lucasU_add_one_sub]
  linear_combination 2 * lucasU_add_two L (n + 1) - L.p * lucasU_add_two L n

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
  | zero => simp [lucasU_zero, lucasV_zero]
  | one => simp [lucasU_one, lucasV_one]
  | more n ih₀ ih₁ =>
    constructor
    · rw [lucasU_add_two, lucasU_add_two, ih₀.1, ih₁.1]
      simp only [pow_add]
      ring
    · rw [lucasV_add_two, lucasV_add_two, ih₀.2, ih₁.2]
      simp only [pow_add]
      ring

-- The positive starting terms may be shifted (for U they are U₁ and U₂).
private theorem recurrence_growth_of_discr_pos (L : LucasSequenceParams) (f : ℕ → ℤ)
    (hrec : ∀ j, f (j + 2) = L.p * f (j + 1) - L.q * f j)
    (hp : 0 < L.p) (hd : 0 < L.p ^ 2 - 4 * L.q)
    (h₀ : 0 < f 0) (h₁ : 0 < f 1) (hinit : L.p * f 0 ≤ 2 * f 1) :
    (∀ j, 0 < f j) ∧ ∀ j, f (j + 1) < f (j + 2) := by
  by_cases hq : L.q < 0
  · have step (j : ℕ) (ha : 0 < f j) (hb : 0 < f (j + 1)) :
        f (j + 1) < f (j + 2) := by
      nlinarith only [hrec j, mul_neg_of_neg_of_pos hq ha,
        mul_nonneg (show 0 ≤ L.p - 1 by omega) hb.le]
    have pos (j : ℕ) : 0 < f j ∧ 0 < f (j + 1) := by
      induction j with
      | zero => exact ⟨h₀, h₁⟩
      | succ j ih => exact ⟨ih.2, ih.2.trans (step j ih.1 ih.2)⟩
    exact ⟨fun j => (pos j).1, fun j => step j (pos j).1 (pos j).2⟩
  · have hq' : 0 < L.q := lt_of_le_of_ne (le_of_not_gt hq) L.q_ne_zero.symm
    have hp₃ : 3 ≤ L.p := by
      by_contra! h
      have hcases : L.p = 1 ∨ L.p = 2 := by omega
      rcases hcases with h | h <;> rw [h] at hd <;> norm_num at hd <;> omega
    -- The recurrence preserves the lower bound f(j+1) ≥ (P/2) f(j).
    have bounds (j : ℕ) : 0 < f j ∧ 0 < f (j + 1) ∧
        L.p * f j ≤ 2 * f (j + 1) := by
      induction j with
      | zero => exact ⟨h₀, h₁, hinit⟩
      | succ j ih =>
        have h : L.p * f (j + 1) < 2 * f (j + 2) := by
          nlinarith only [hrec j, mul_le_mul_of_nonneg_left ih.2.2 hp.le, mul_pos hd ih.1]
        have hNext : 0 < f (j + 2) := by
          have hprod : 0 < L.p * f (j + 1) := mul_pos hp ih.2.1
          omega
        exact ⟨ih.2.1, hNext, h.le⟩
    refine ⟨fun j => (bounds j).1, fun j => ?_⟩
    nlinarith only [(bounds (j + 1)).2.2, (bounds j).2.1,
      mul_nonneg (show 0 ≤ L.p - 3 by omega) (bounds j).2.1.le]

private theorem lucasU_growth_of_pos (L : LucasSequenceParams) (hp : 0 < L.p)
    (hd : 0 < L.p ^ 2 - 4 * L.q) :
    (∀ j, 0 < lucasU L (j + 1)) ∧ ∀ j, lucasU L (j + 2) < lucasU L (j + 3) := by
  have growth := recurrence_growth_of_discr_pos L (fun j => lucasU L (j + 1))
    (fun j => by simpa only [Nat.add_right_comm] using lucasU_add_two L (j + 1)) hp hd
    (by rw [lucasU_one]; decide) (by rw [lucasU_two]; exact hp)
    (by rw [lucasU_one, lucasU_two, mul_one]; omega)
  simpa only [Nat.add_assoc] using growth

private theorem lucasV_growth_of_pos (L : LucasSequenceParams) (hp : 0 < L.p)
    (hd : 0 < L.p ^ 2 - 4 * L.q) :
    (∀ j, 0 < lucasV L j) ∧ ∀ j, lucasV L (j + 1) < lucasV L (j + 2) :=
  recurrence_growth_of_discr_pos L (lucasV L) (lucasV_add_two L) hp hd
    (by rw [lucasV_zero]; decide) (by rwa [lucasV_one])
    (by rw [lucasV_zero, lucasV_one, mul_comm L.p 2])

private theorem lucasU_three (L : LucasSequenceParams) : lucasU L 3 = L.p ^ 2 - L.q := by
  rw [lucasU_add_two L 1, lucasU_two, lucasU_one, pow_two, mul_one]

private theorem three_le_abs_lucasU_three (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (he : ¬ (|L.p| = 1 ∧ L.q = -1)) :
    3 ≤ |lucasU L 3| := by
  rw [lucasU_three]
  apply le_trans _ (le_abs_self _)
  rcases lt_or_gt_of_ne L.q_ne_zero with hq | hq
  · rw [← sq_abs]
    have hp := abs_pos.mpr hP
    by_cases h : |L.p| = 1
    · have hq' : L.q ≠ -1 := fun e => he ⟨h, e⟩
      rw [h, one_pow]
      omega
    · have h₂ : 2 ≤ |L.p| := by omega
      nlinarith only [hq, mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ |L.p| + 2 by omega),
        show L.q ≤ -1 by omega]
  · omega

/-- **Growth and positivity of Lucas sequences with positive discriminant.** Let $P, Q$ be
integers with $P \neq 0$, $Q \neq 0$ and $D = P^2 - 4Q > 0$, and let $U = U(P, Q)$ and
$V = V(P, Q)$ be the Lucas sequences. Then $|U_n| < |U_{n+1}|$ for every $n \ge 2$ and
$|V_n| < |V_{n+1}|$ for every $n \ge 1$; if $P > 0$, then $U_n > 0$ for every $n \ge 1$ and
$V_n > 0$ for every $n \ge 0$; and $|U_3| \ge 3$ unless $|P| = 1$ and $Q = -1$.

When $Q \neq 0$ and $D > 0$, the condition $P \neq 0$ is equivalent to the pair $(P, Q)$ being
nondegenerate (Theorem 2.1 of the source).

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 2.9 (`integers-2025-A107-lem-2-9`). -/
public theorem lucas_abs_strictMono_of_discr_pos
    (L : LucasSequenceParams) (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) :
    (∀ n, 2 ≤ n → |lucasU L n| < |lucasU L (n + 1)|) ∧
      (∀ n, 1 ≤ n → |lucasV L n| < |lucasV L (n + 1)|) ∧
      (0 < L.p → (∀ n, 1 ≤ n → 0 < lucasU L n) ∧ ∀ n, 0 < lucasV L n) ∧
      (¬ (|L.p| = 1 ∧ L.q = -1) → 3 ≤ |lucasU L 3|) := by
  have positive (M : LucasSequenceParams) (hp : 0 < M.p) (hd : 0 < M.p ^ 2 - 4 * M.q) :
      (∀ n, 2 ≤ n → |lucasU M n| < |lucasU M (n + 1)|) ∧
      (∀ n, 1 ≤ n → |lucasV M n| < |lucasV M (n + 1)|) ∧
      (∀ n, 1 ≤ n → 0 < lucasU M n) ∧ ∀ n, 0 < lucasV M n := by
    obtain ⟨hu, hgu⟩ := lucasU_growth_of_pos M hp hd
    obtain ⟨hv, hgv⟩ := lucasV_growth_of_pos M hp hd
    have hu' (n : ℕ) (hn : 1 ≤ n) : 0 < lucasU M n := by
      simpa only [Nat.sub_add_cancel hn] using hu (n - 1)
    refine ⟨fun n hn => ?_, fun n hn => ?_, hu', hv⟩
    · rw [abs_of_pos (hu' n (by omega)), abs_of_pos (hu' (n + 1) (by omega))]
      have h := hgu (n - 2)
      rwa [Nat.sub_add_cancel hn, show n - 2 + 3 = n + 1 by omega] at h
    · rw [abs_of_pos (hv n), abs_of_pos (hv (n + 1))]
      have h := hgv (n - 1)
      rwa [Nat.sub_add_cancel hn, show n - 1 + 2 = n + 1 by omega] at h
  have growth : (∀ n, 2 ≤ n → |lucasU L n| < |lucasU L (n + 1)|) ∧
      ∀ n, 1 ≤ n → |lucasV L n| < |lucasV L (n + 1)| := by
    by_cases hp : 0 < L.p
    · obtain ⟨hu, hv, _⟩ := positive L hp hD
      exact ⟨hu, hv⟩
    · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
      have hp' : 0 < M.p := by change 0 < -L.p; omega
      have hd' : 0 < M.p ^ 2 - 4 * M.q := by simpa only [M, neg_sq] using hD
      have hu (j : ℕ) : |lucasU M j| = |lucasU L j| := by
        rw [(lucasU_lucasV_neg_p L j).1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hv (j : ℕ) : |lucasV M j| = |lucasV L j| := by
        rw [(lucasU_lucasV_neg_p L j).2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ⟨by simpa only [hu] using (positive M hp' hd').1,
        by simpa only [hv] using (positive M hp' hd').2.1⟩
  exact ⟨growth.1, growth.2, fun hp => (positive L hp hD).2.2,
    three_le_abs_lucasU_three L hP hD⟩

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
    have growth := lucasU_growth_of_pos M hp hd
    have hmono : StrictMono (fun j : ℕ => lucasU M (j + 2)) :=
      strictMono_nat_of_lt_succ growth.2
    have hn' : lucasU M 2 < lucasU M n := by
      simpa only [zero_add, Nat.sub_add_cancel (show 2 ≤ n by omega)] using
        hmono (show 0 < n - 2 by omega)
    have hk : 0 < lucasU M k := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using growth.1 (k - 1)
    have hkn' : lucasU M k < lucasU M n := by
      by_cases h : k = 1
      · rw [h, lucasU_one]
        exact (show 1 ≤ lucasU M 2 by rw [lucasU_two]; omega).trans_lt hn'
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
