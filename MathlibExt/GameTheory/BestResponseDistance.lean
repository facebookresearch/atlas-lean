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

/-! # Moving a mixed strategy onto its best-response face -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BestResponseDistance

open Finset
variable {I : Type*} [Fintype I]

/-- **Mixed actions attaining a best-response payoff.** Fix a finite action set and hold the
other players' play fixed, so $u_i$ is the expected payoff of pure action $i$. The face at
$M=\max_i u_i$ consists of nonnegative mass functions of total one and expected payoff $M$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, characterizes equilibrium
using pure payoffs for fixed opponents. The face notation for one player is defined here. -/
def Face (u : I → ℝ) (M : ℝ) (q : I → ℝ) :=
  (∀ i, 0 ≤ q i) ∧ (∑ i, q i)=1 ∧ (∑ i, q i * u i)=M

private theorem supported {u q : I → ℝ} {M : ℝ} (hu : ∀ i, u i ≤ M) (h : Face u M q)
    {i : I} (lo : u i < M) : q i=0 := by
  have nn (j : I) : 0 ≤ q j * (M - u j) := mul_nonneg (h.1 j) (sub_nonneg.mpr (hu j))
  have eq : (∑ j, q j * (M - u j))= 0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul, h.2.1, h.2.2]; ring
  have le := single_le_sum (fun j _ => nn j) (mem_univ i); rw [eq] at le
  exact (mul_eq_zero.mp (le_antisymm le (nn i))).resolve_right (sub_pos.mpr lo).ne'

/-- **Exact total variation distance to best replies.** Let $p$ be a probability vector on
a finite set, with real pure payoffs $u_i$ bounded above by an attained maximum $M$. The
smallest half-$ℓ^1$ distance from $p$ to any mixed action of expected payoff $M$ equals the
total probability assigned to actions of payoff strictly below $M$. Sending that mass to a
single attaining action is enough; ties at the maximum are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, identifies the support of
equilibrium strategies. The distance formula and the attaining projection are proved here. -/
theorem projection (u p : I → ℝ) (M : ℝ) (top : I) (ht : u top = M) (hu : ∀ i, u i ≤ M)
    (hp : ∀ i, 0 ≤ p i) (sum_p : (∑ i, p i) = 1) :
    IsLeast {v : ℝ | ∃ q, Face u M q ∧ v = (∑ i, |p i - q i|) / 2}
      (∑ i, if u i < M then p i else 0) := by
  classical
  let a := fun i => if u i < M then p i else 0
  let z := ∑ i, a i
  have hn (i : I) : 0 ≤ a i := by dsimp [a]; split_ifs <;> simp [hp]
  have hz : 0 ≤ z := sum_nonneg fun i _ => hn i
  have tv (q : I → ℝ) (mass : (∑ i, q i)=1) :
      (∑ i, |p i - q i|) / 2 = ∑ i, max 0 (p i - q i) := by
    have e (i : I) : |p i - q i| = 2 * max 0 (p i - q i) - (p i - q i) := by
      rcases le_total (q i) (p i) with le | le
      · rw [abs_of_nonneg (sub_nonneg.mpr le), max_eq_right (sub_nonneg.mpr le)]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr le), max_eq_left (sub_nonpos.mpr le)]; ring
    simp_rw [e]; rw [sum_sub_distrib, sum_sub_distrib,← mul_sum, sum_p, mass]; ring
  let q := fun i => p i - a i + (if i=top then z else 0)
  have qn (i : I) : 0 ≤ q i := by dsimp [q, a]; split_ifs <;> linarith [hp i]
  have sumq : (∑ i, q i)=1 := by
    dsimp [q]; rw [sum_add_distrib, sum_sub_distrib, sum_p]; simp [z]
  have qface : Face u M q := by
    refine ⟨qn, sumq, ?_⟩
    calc
      _ = ∑ i, q i * M := by
        apply sum_congr rfl; intro i _; rcases (hu i).lt_or_eq with bad|eq
        · have ne : i ≠ top := by rintro rfl; linarith
          simp [q, a, bad, ne]
        · rw [eq]
      _ = M := by rw [← sum_mul, sumq, one_mul]
  constructor
  · refine ⟨q, qface, ?_⟩; rw [tv q sumq]; apply sum_congr rfl; intro i _
    by_cases same : i=top
    · subst i; simp [q, a, ht, max_eq_left (neg_nonpos.mpr hz)]
    · dsimp [q]; simp [same, max_eq_right (hn i), a]
  · rintro _ ⟨q', h, rfl⟩; rw [tv q' h.2.1]; apply sum_le_sum; intro i _
    by_cases lt : u i < M
    · simp [lt, supported hu h lt, max_eq_right (hp i)]
    · simp [lt]

/-- **Gap-weighted regret bounds.** Suppose the pure-action maximum is $M$ and every smaller
payoff lies between $M-H$ and $M-h$. For a finite mixed action, the loss in expected payoff
from not best responding is between $h$ and $H$ times its suboptimal mass. The exact loss is
the probability-weighted sum of all individual gaps, so a pure action attaining a gap attains
its corresponding bound. The comparison remains valid when there are no inferior actions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 4.3.7, p. 84, distinguishes supporting
best replies from other actions. The quantitative comparison with total lost mass is proved here. -/
theorem regret_interval (u p : I → ℝ) (M h H : ℝ) (hu : ∀ i, u i ≤ M) (hp : ∀ i, 0 ≤ p i)
    (norm : (∑ i, p i) = 1) (gaps : ∀ i, u i < M → M - u i ∈ Set.Icc h H) :
    let z := ∑ i, if u i < M then p i else 0
    M - (∑ i, p i * u i) = ∑ i, p i * (M - u i) ∧
    M - (∑ i, p i * u i) ∈ Set.Icc (h * z) (H * z) := by
  intro z
  have eq : M - (∑ i, p i * u i) = ∑ i, p i * (M - u i) := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,← sum_mul, norm, one_mul]
  refine ⟨eq, ?_⟩; rw [eq]; dsimp [z]; rw [mul_sum, mul_sum]; constructor <;>
    apply sum_le_sum <;> intro i _ <;> by_cases lt : u i < M
  · simpa [lt, mul_comm] using mul_le_mul_of_nonneg_left (gaps i lt).1 (hp i)
  · simp [(hu i).eq_of_not_lt lt]
  · simpa [lt, mul_comm] using mul_le_mul_of_nonneg_left (gaps i lt).2 (hp i)
  · simp [(hu i).eq_of_not_lt lt]

end MathlibExt.GameTheory.BestResponseDistance
