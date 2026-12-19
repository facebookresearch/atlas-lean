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

/-! # The welfare term when coarse play is replaced by independent marginals -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoarseProductWelfare

open Finset

/-- **Payoff under a joint action law.** For finite row and column menus, sum the payoff of
each outcome times its joint probability. We use unnormalized finite sums in intermediate
identities; the transfer theorem assumes a nonnegative law with unit mass. Its independent
comparison law has exactly the same marginals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
use joint action probabilities. This expected-payoff notation is defined here. -/
def pay {I J : Type*} [Fintype I] [Fintype J] (μ u : I → J → ℝ) := ∑ i, ∑ j, μ i j * u i j

/-- **Exact coarse-to-product deviation transfer.** Compare a joint action law with its
independent marginals. For any fixed row and fixed column deviations, their expected reward
terms are unchanged. The sum of their two deviation gains under independent play equals
the sum under joint play plus joint expected welfare minus independent expected welfare.
Hence any terms of welfare depending only on one player's action can be removed from this
correction. Neither independence of the original recommendations nor obedience is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, the footnote discussing (8.17), p. 163, distinguishes
fixed deviations from conditional ones. This exact payoff transfer is proved here. -/
theorem transfer {I J : Type*} [Fintype I] [Fintype J] (μ A B : I → J → ℝ)
    (unit : (∑ i, ∑ j, μ i j) = 1) (r : I) (c : J) (f : I → ℝ) (g : J → ℝ) :
    let p := fun i => ∑ j, μ i j; let q := fun j => ∑ i, μ i j; let π := fun i j => p i * q j
    let dev := fun law => pay law (fun _ j => A r j) - pay law A +
      (pay law (fun i _ => B i c) - pay law B)
    let W := fun i j => A i j + B i j - f i - g j
    dev π - dev μ = pay μ W - pay π W := by
  intro p q π dev W
  have p1 : (∑ i, p i) = 1 := unit
  have q1 : (∑ j, q j) = 1 := by dsimp [q]; rw [sum_comm]; exact unit
  have left (l : I → ℝ) : pay π (fun i _ => l i) = pay μ (fun i _ => l i) := by
    dsimp [pay, π]; simp_rw [← sum_mul,← mul_sum, q1, mul_one]; rfl
  have right (l : J → ℝ) : pay π (fun _ j => l j) = pay μ (fun _ j => l j) := by
    unfold pay; rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i j => μ i j * l j)]
    dsimp [π]; simp_rw [← sum_mul, p1, one_mul]; rfl
  dsimp only [dev, W]; rw [left, right]
  have expand (ν : I → J → ℝ) : pay ν W =
      pay ν A + pay ν B - pay ν (fun i _ => f i) - pay ν (fun _ j => g j) := by
    dsimp [pay, W]; simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  change _ = pay μ W - pay π W; rw [expand, expand, left, right]; ring

/-- **Sharp oscillation bound for the transfer term.** For two probability laws of equal
mass on finite outcomes, if a residual welfare function lies in $[l,h]$, its expected change
in absolute value is at most $(h-l)$ times total variation. Applied after removing the
one-action terms in the preceding identity, this bounds the total independent deviation gain
by the joint gain plus the displayed allowance. In a zero-sum game that allowance is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, pp. 143–144, uses linear expected
gains. The oscillation-sensitive correction for the independence comparison is proved here. -/
theorem allowance {I J : Type*} [Fintype I] [Fintype J] (μ π w : I → J → ℝ) (l h : ℝ)
    (mass : (∑ i, ∑ j, μ i j) = ∑ i, ∑ j, π i j) (box : ∀ i j, w i j ∈ Set.Icc l h) :
    |pay μ w - pay π w| ≤ (h - l) * ((∑ i, ∑ j,|μ i j - π i j|) / 2) := by
  let m := (h + l) / 2
  have adj (ν : I → J → ℝ) : (∑ i, ∑ j, ν i j * (w i j - m)) = pay ν w - (∑ i, ∑ j, ν i j) * m := by
    dsimp [pay]; simp_rw [mul_sub, sum_sub_distrib,← sum_mul]
  have id : pay μ w - pay π w = ∑ i, ∑ j, (μ i j - π i j) * (w i j - m) := by
    simp_rw [sub_mul, sum_sub_distrib]; rw [adj, adj, mass]; ring
  rw [id]; calc
    _ ≤ ∑ i, ∑ j,|(μ i j - π i j) * (w i j - m)| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j,|μ i j - π i j| * ((h - l) / 2) := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); apply abs_le.mpr
      dsimp [m]; constructor <;> linarith [(box i j).1, (box i j).2]
    _ = _ := by simp_rw [← sum_mul]; ring

/-- **The variation coefficient cannot be decreased.** Put equal probability on the two
agreements of a binary coordination game. One player's sole rewarding outcome is first-first
and the other's is second-second, each worth one. Switching permanently to the respective
favorite is neutral for both under the joint law. Under the uniform product of its marginals,
the same deviations each gain one quarter. The welfare span is one and total variation is one
half, so the transfer bound is attained by a coarse equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 7.2.1, p. 142, motivates coordination with
different favorite agreements. This binary equality construction is proved here. -/
theorem sharp : let μ := fun i j : Bool => if i=j then (1 / 2 : ℝ) else 0
    let π := fun _ _ : Bool => (1 / 4 : ℝ); let A := fun i j : Bool => if i && j then (1 : ℝ) else 0
    let B := fun i j : Bool => if !i && !j then (1 : ℝ) else 0
    (∀ i, pay μ (fun _ j => A i j) ≤ pay μ A) ∧ (∀ j, pay μ (fun i _ => B i j) ≤ pay μ B) ∧
      pay π (fun _ j => A true j) - pay π A = 1 / 4 ∧
      pay π (fun i _ => B i false) - pay π B = 1 / 4 ∧
      (∑ i, ∑ j,|μ i j - π i j|) / 2 = 1 / 2 := by
  intro μ π A B; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num [pay, μ, A]
  · intro j; cases j <;> norm_num [pay, μ, B]
  all_goals norm_num [pay, μ, π, A, B]

end MathlibExt.GameTheory.CoarseProductWelfare
