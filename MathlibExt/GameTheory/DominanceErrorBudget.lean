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

/-! # Finite mixtures in successive approximate row eliminations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DominanceErrorBudget

open Finset

/-- **A lottery replacement with row-specific deficits.** For each old row $i$, the numbers
$K_{ij}$ form a probability law on the finite set $J$ of new rows. The deficits $e_i$ are real
and need not be nonnegative. Against every pure column the replacement's
expected payoff is at least the old payoff minus $e_i$. The column set is common to the two
games and need not be finite. This is a payoff guarantee, not a claim of strict dominance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (2.9) and Exercise 2.c, p. 41, compare a
row to a convex mixture of others. The approximate replacement certificate is defined here. -/
def Replaces {I J C : Type*} [Fintype J] (A : I → C → ℝ) (B : J → C → ℝ)
    (K : I → J → ℝ) (e : I → ℝ) :=
  ∀ i, (∀ j, 0 ≤ K i j) ∧ (∑ j, K i j) = 1 ∧ ∀ c, A i c ≤ (∑ j, K i j * B j c) + e i

/-- **Successive eliminations average later errors rather than maximizing them.** Compose a
replacement from the original rows to a finite set $J$ of intermediate rows with another from those
rows to a finite set $H$ of final rows. The composed row probabilities are the usual products summed
over intermediate rows. The guaranteed deficit for an original row is its own first-stage error plus
the average of the second-stage errors under its replacement. The same lottery works against all
columns; an intermediate row assigned probability zero contributes no error.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, equation (2.9), p. 41, is a single exact comparison.
The row-dependent two-stage certificate and its propagated error are proved here. -/
theorem compose {I J H C : Type*} [Fintype J] [Fintype H] (A : I → C → ℝ) (B : J → C → ℝ)
    (F : H → C → ℝ) (K : I → J → ℝ) (L : J → H → ℝ) (e : I → ℝ) (d : J → ℝ)
    (first : Replaces A B K e) (second : Replaces B F L d) :
    Replaces A F (fun i h => ∑ j, K i j * L j h) (fun i => e i+∑ j, K i j * d j) := by
  intro i
  refine ⟨fun h => sum_nonneg fun j _ => mul_nonneg ((first i).1 j) ((second j).1 h), ?_, ?_⟩
  · rw [sum_comm]; simp_rw [← mul_sum, fun j => (second j).2.1, mul_one]; exact (first i).2.1
  · intro c
    have le := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left ((second j).2.2 c) ((first i).1 j))
    simp_rw [mul_add, mul_sum] at le; rw [sum_add_distrib, sum_comm] at le
    simp_rw [sum_mul, mul_assoc]; linarith [(first i).2.2 c]

/-- **Security transfer and sharpness.** Let $I$ and $J$ be finite sets of old and new rows, and
let $p$ be nonnegative weights on $I$. With $q_j=\sum_i p_iK_{ij}$ and error $\sum_i p_ie_i$,
against every column the $p$-weighted old payoff minus that error is at most the $q$-weighted
new payoff. The constant is attainable: for any normalized replacement rows and any chosen row
errors, a single column with zero replacement payoffs and original payoffs equal to those
errors attains exact equality. In the unit-mass case $\sum_ip_i=1$, $q$ is a nonnegative mixed
strategy with $\sum_jq_j=\sum_ip_i=1$, the error is the average of the row errors, and a
security floor $v$ transfers to a floor $v-\sum_ip_ie_i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.c, p. 41, asks about ignoring an exactly
dominated row. This mixed security guarantee and the equality example are proved here. -/
theorem transfer {I J C : Type*} [Fintype I] [Fintype J] (A : I → C → ℝ) (B : J → C → ℝ)
    (K : I → J → ℝ) (e p : I → ℝ) (rep : Replaces A B K e) (nn : ∀ i, 0 ≤ p i) :
    let q := fun j => ∑ i, p i * K i j; let err := ∑ i, p i * e i
    (∀ c, (∑ i, p i * A i c) - err ≤ ∑ j, q j * B j c) ∧
      Replaces (fun i (_ : Unit) => e i) (fun _ _ => 0) K e ∧
      (∑ i, p i * e i) - (∑ j, q j * 0) = err := by
  intro q err; refine ⟨?_, ?_, by simp [err]⟩
  · intro c; have le := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left ((rep i).2.2 c) (nn i))
    simp_rw [mul_add, mul_sum] at le; rw [sum_add_distrib, sum_comm] at le
    dsimp [q, err]; simp_rw [sum_mul, mul_assoc]; linarith
  · intro i; exact ⟨(rep i).1, (rep i).2.1, by simp⟩

end MathlibExt.GameTheory.DominanceErrorBudget
