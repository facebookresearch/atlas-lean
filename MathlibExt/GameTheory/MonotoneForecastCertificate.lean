/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A block certificate for ordered quadratic forecasts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MonotoneForecastCertificate

open Finset

/-- **Weighted squared reporting error.** For bins $0,\ldots,n$ with observed binary event
rates $y_i$, real reports $q_i$ and bin masses $w_i$, sum $w_i(q_i-y_i)^2$. By the next
theorem, this differs from the expected quadratic forecast loss only by a constant independent
of the reports. The algebra below does not require the entries to lie in the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.1, p. 293, discusses calibration by bins; §16.3.2, p. 294,
obtains the quadratic scoring rule from Proposition 16.3.1. This ordered loss is defined here. -/
def loss (n : ℕ) (w y q : ℕ → ℝ) := ∑ i ∈ range (n + 1), w i * (q i - y i) ^ 2

/-- **Expected quadratic loss is the squared error plus a report-free constant.** For bins
$0,\ldots,n$ with weights $w_i$, event rates $y_i$ and reports $q_i$, the weighted expected
quadratic loss $\sum_i w_i\bigl(y_i(q_i-1)^2+(1-y_i)q_i^2\bigr)$ equals the weighted squared
error plus $\sum_i w_i y_i(1-y_i)$, which does not depend on the reports.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, obtains the quadratic scoring rule. This
identity is derived here. -/
theorem expected_loss_eq (n : ℕ) (w y q : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), w i * (y i * (q i - 1) ^ 2 + (1 - y i) * q i ^ 2) =
      loss n w y q + ∑ i ∈ range (n + 1), w i * (y i * (1 - y i)) := by
  unfold loss
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem parts (n : ℕ) (z d : ℕ → ℝ) : let P := fun j => ∑ i ∈ range (j + 1), z i
    (∑ i ∈ range (n + 1), z i * d i) = P n * d n+∑ j ∈ range n, P j * (d j - d (j + 1)) := by
  intro P; induction n with
  | zero => simp [P]
  | succ n ih =>
    have next : P (n + 1) = P n + z (n + 1) := sum_range_succ ..
    rw [sum_range_succ (n := n + 1), ih, next, sum_range_succ]; ring

/-- **Exact excess loss from a monotone block certificate.** Suppose fitted values $q_i$ are
nondecreasing, all bin weights are strictly positive, and the cumulative residuals
$P_j=\sum_{i≤j}w_i(y_i-q_i)$ are nonnegative, with $P_n=0$. At every strict fitted jump
require $P_j=0$. For every nondecreasing competitor $v$, excess loss is the sum of its
weighted squared distance to $q$ and $2\sum_{j<n}P_j(v_{j+1}-v_j)$. The weighted distance is
nonnegative and at most the excess loss. Consequently, among nondecreasing reports, $q$
minimizes the loss, uniquely on the used bins $0,\ldots,n$, and the distance bounds how far
any nearly optimal competing reports can move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, obtains the quadratic scoring rule from
Proposition 16.3.1. The ordered-bin certificate, exact excess and unique minimizer are proved here.
-/
theorem certify (n : ℕ) (w y q : ℕ → ℝ) (pos : ∀ i ≤ n, 0 < w i)
    (mono : ∀ i < n, q i ≤ q (i + 1)) : let P := fun j => ∑ i ∈ range (j + 1), w i * (y i - q i)
    (∀ j < n, 0 ≤ P j) → P n=0 → (∀ j < n, q j < q (j + 1) → P j=0) →
    ∀ v : ℕ → ℝ, (∀ j < n, v j ≤ v (j + 1)) →
      let D := ∑ i ∈ range (n + 1), w i * (v i - q i) ^ 2
      loss n w y v - loss n w y q = D + 2*∑ j ∈ range n, P j * (v (j + 1) - v j) ∧
        D ≤ loss n w y v - loss n w y q ∧ 0 ≤ D ∧ loss n w y q ≤ loss n w y v ∧
        (loss n w y v=loss n w y q ↔ ∀ i ≤ n, v i=q i) := by
  intro P nn endP flat v mv D
  have orth (j) (hj : j < n) : P j * (q (j + 1) - q j)=0 := by
    rcases (mono j hj).eq_or_lt with eq|lt
    · rw [eq, sub_self, mul_zero]
    · rw [flat j hj lt, zero_mul]
  have ip := parts n (fun i => w i * (y i - q i)) (fun i => v i - q i)
  change _ = P n * (v n - q n) + _ at ip; rw [endP, zero_mul, zero_add] at ip
  have part : (∑ i ∈ range (n + 1), w i * (y i - q i) * (v i - q i)) =
      -(∑ j ∈ range n, P j * (v (j + 1) - v j)) := by
    rw [ip,← sum_neg_distrib]; apply sum_congr rfl; intro j hj; dsimp only
    change P j * ((v j - q j) - (v (j + 1) - q (j + 1))) = _; linarith [orth j (mem_range.mp hj)]
  have eq : loss n w y v - loss n w y q = D + 2*∑ j ∈ range n, P j * (v (j + 1) - v j) := by
    have expand : loss n w y v - loss n w y q =
        D - 2*∑ i ∈ range (n + 1), w i * (y i - q i) * (v i - q i) := by
      dsimp [loss, D]; rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl; intro i _; ring
    rw [expand, part]; ring
  have slack := sum_nonneg (s := range n) (fun j hj =>
    mul_nonneg (nn j (mem_range.mp hj)) (sub_nonneg.mpr (mv j (mem_range.mp hj))))
  have Dnn : 0 ≤ D := sum_nonneg fun j hj =>
    mul_nonneg (pos j (by simpa using hj)).le (sq_nonneg _)
  refine ⟨eq, by linarith, Dnn, by linarith, ?_⟩; constructor
  · intro tie i hi
    have dn j (hj : j ∈ range (n + 1)) : 0 ≤ w j * (v j - q j) ^ 2 :=
      mul_nonneg (pos j (by simpa using hj)).le (sq_nonneg _)
    have bound := single_le_sum dn (show i ∈ range (n + 1) by simpa using hi)
    change _ ≤ D at bound
    have z : w i * (v i - q i) ^ 2 = 0 := le_antisymm (by linarith) (dn _ (by simpa using hi))
    exact sub_eq_zero.mp (by simpa using (mul_eq_zero.mp z).resolve_left (pos i hi).ne')
  · intro same; unfold loss; apply sum_congr rfl; intro i hi; rw [same i (by simpa using hi)]

/-- **An inverted adjacent pair pools at its weighted mean.** For two bins with positive
weights, if their observed rates $a,b$ satisfy $b≤a$, any pair of ordered reports incurs
at least the loss of using the common weighted mean in both bins. Equality requires both
reports to be that mean, even in a tie of observation rates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.1, p. 293, and §16.3.2, p. 294, provide the bin setting
and the quadratic scoring rule. The two-bin pooling solution is derived here. -/
theorem pooled_pair (A B a b u v : ℝ) (hA : 0 < A) (hB : 0 < B) (inv : b ≤ a) (ord : u ≤ v) :
    let m := (A * a + B * b) / (A + B)
    A * (m - a) ^ 2 + B * (m - b) ^ 2 ≤ A * (u - a) ^ 2 + B * (v - b) ^ 2 ∧
      (A * (m - a) ^ 2 + B * (m - b) ^ 2 = A * (u - a) ^ 2 + B * (v - b) ^ 2 ↔ u=m ∧ v=m) := by
  intro m; have den := add_pos hA hB
  have id : m * (A + B) = A * a + B * b := div_mul_cancel₀ _ den.ne'
  have am : m ≤ a := (div_le_iff₀ den).2 (by nlinarith [mul_le_mul_of_nonneg_left inv hB.le])
  have eq : A * (u - a) ^ 2 + B * (v - b) ^ 2 - (A * (m - a) ^ 2 + B * (m - b) ^ 2) =
      A * (u - m) ^ 2 + B * (v - m) ^ 2 + 2 * A * (a - m) * (v - u) := by
    linear_combination 2 * (v - m) * id
  have su := mul_nonneg hA.le (sq_nonneg (u - m)); have sv := mul_nonneg hB.le (sq_nonneg (v - m))
  have st := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * A) (sub_nonneg.mpr am))
    (sub_nonneg.mpr ord)
  refine ⟨by linarith,⟨?_, ?_⟩⟩
  · intro tie; constructor
    · by_contra! h; have z := mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr h)); linarith
    · by_contra! h; have z := mul_pos hB (sq_pos_of_ne_zero (sub_ne_zero.mpr h)); linarith
  · rintro ⟨rfl, rfl⟩; rfl

end MathlibExt.GameTheory.MonotoneForecastCertificate
