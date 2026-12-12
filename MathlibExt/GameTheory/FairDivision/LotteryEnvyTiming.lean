/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # When the cash adjustment in a random allocation must be fixed -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LotteryEnvyTiming

open Finset

/-- **Nonnegative envy tolerance for a pair of signed gaps.** Paying $t$ to the first agent
and charging $t$ to the second changes their respective rival-minus-own gaps to $a-2t$ and
$b+2t$. A transfer is unrestricted in sign and agents value money linearly in the same units.
The least nonnegative tolerance permitting both inequalities is $\max(0,(a+b)/2)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, compares the values
of allocated pieces up to a tolerance. This two-agent transfer price is defined here. -/
def price (a b : ℝ) := max 0 ((a + b) / 2)

private theorem pair (a b e : ℝ) :
    (0 ≤ e ∧ ∃ t : ℝ, a - 2 * t ≤ e ∧ b + 2 * t ≤ e) ↔ price a b ≤ e := by
  rw [price, max_le_iff]; constructor
  · rintro ⟨nn, t, h, k⟩; exact ⟨nn, by linarith⟩
  · rintro ⟨nn, h⟩; exact ⟨nn, (a - b) / 4, by linarith, by linarith⟩

/-- **Three timings of the envy comparison.** A finite nonempty set of possible allocations
has signed envy gaps $a_s,b_s$ before transfers. For comparison in expectation with a single
cash payment, the price is $P(Ea,Eb)$, where $P$ denotes the two-gap price. For comparison
in every state with a single fixed payment, it is $P(\max a,\max b)$. If payment can instead
be chosen after observing the state, it is $\max_s P(a_s,b_s)$. These prices are in increasing
order from expectation to adaptive to fixed-statewise. The statewise requirements apply even
to listed states of probability zero. There are no liquidity or sign restrictions on payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, defines envy tolerance.
These allocation-lottery and timing formulas are proved here. -/
theorem timings {I : Type*} [Fintype I] [Nonempty I] (a b w : I → ℝ)
    (nn : ∀ i, 0 ≤ w i) (mass : (∑ i, w i) = 1) (e : ℝ) :
    let E := fun g : I → ℝ => ∑ i, w i * g i; let M := fun g : I → ℝ => univ.sup' univ_nonempty g
    let pre := price (E a) (E b); let flex := M (fun i => price (a i) (b i))
    let fixed := price (M a) (M b)
    ((0 ≤ e ∧ ∃ t : ℝ, E (fun i => a i - 2 * t) ≤ e ∧ E (fun i => b i + 2 * t) ≤ e) ↔ pre ≤ e) ∧
      ((0 ≤ e ∧ ∃ t : ℝ, ∀ i, a i - 2 * t ≤ e ∧ b i + 2 * t ≤ e) ↔ fixed ≤ e) ∧
      ((0 ≤ e ∧ ∃ t : I → ℝ, ∀ i, a i - 2 * t i ≤ e ∧ b i + 2 * t i ≤ e) ↔ flex ≤ e) ∧
      pre ≤ flex ∧ flex ≤ fixed := by
  intro E M pre flex fixed
  have top (g : I → ℝ) (i : I) : g i ≤ M g := le_sup' g (mem_univ i)
  obtain ⟨i, _, Imax⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty a
  obtain ⟨j, _, Jmax⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty b
  change M a=a i at Imax; change M b=b j at Jmax
  have nz : 0 ≤ flex := (le_max_left ..).trans (top (fun k => price (a k) (b k)) i)
  have val (k) : price (a k) (b k) ≤ flex := top (fun s => price (a s) (b s)) k
  constructor
  · dsimp [pre, E]
    simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,← sum_mul, mass, one_mul]
    exact pair ..
  constructor
  · rw [← pair]; constructor
    · rintro ⟨p, t, h⟩; exact ⟨p, t, by linarith [(h i).1], by linarith [(h j).2]⟩
    · rintro ⟨p, t, h, k⟩; exact ⟨p, t, fun z => ⟨by linarith [top a z], by linarith [top b z]⟩⟩
  constructor
  · constructor
    · rintro ⟨p, t, h⟩; apply sup'_le; intro k _; exact (pair ..).1 ⟨p, t k, h k⟩
    · intro h; refine ⟨nz.trans h, fun k => (a k - b k) / 4, ?_⟩; intro k
      have upper := (le_max_right ..).trans ((val k).trans h); constructor <;> linarith
  constructor
  · apply max_le nz; have per (k) : (a k + b k) / 2 ≤ flex := (le_max_right ..).trans (val k)
    have z := sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_left (per k) (nn k)
    simp_rw [← mul_div_assoc, mul_add] at z
    rw [← sum_div, sum_add_distrib,← sum_mul, mass, one_mul] at z
    exact z
  · apply sup'_le; intro k _; apply max_le_max le_rfl; linarith [top a k, top b k]

/-- **Strict value of observing the allocation.** Suppose the least fixed statewise tolerance
is positive. Allowing state-dependent transfers gives exactly the same tolerance if and only
if some state simultaneously maximizes both agents' pre-transfer envy gaps. Otherwise the
adaptive price is strictly lower. Ties among states are allowed and no probability weights
are needed in this comparison.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, uses pairwise envy
gaps. The simultaneous-maximizer criterion is proved here. -/
theorem equality {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) :
    let M := fun g : I → ℝ => univ.sup' univ_nonempty g
    0 < price (M a) (M b) → (M (fun i => price (a i) (b i)) = price (M a) (M b) ↔
      ∃ i, a i=M a ∧ b i=M b) := by
  intro M pos
  have top (g : I → ℝ) (i : I) : g i ≤ M g := le_sup' _ (mem_univ _)
  obtain ⟨i, _, hit⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun j => price (a j) (b j))
  change M _ = _ at hit
  constructor
  · intro eq; rw [hit] at eq; dsimp [price] at eq pos; refine ⟨i, ?_, ?_⟩ <;>
      grind [top a i, top b i]
  · rintro ⟨k, h, l⟩; rw [hit]; apply le_antisymm
    · apply max_le_max le_rfl; linarith [top a i, top b i]
    · rw [← h,← l,← hit]; exact top (fun s => price (a s) (b s)) k

end MathlibExt.GameTheory.LotteryEnvyTiming
