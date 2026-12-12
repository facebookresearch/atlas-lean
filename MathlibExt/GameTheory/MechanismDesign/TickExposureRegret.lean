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

/-! # Worst bundle regret against tick-separated rival prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TickExposureRegret

open Finset

/-- **Bundle utility at rival prices.** A bidder with valuation $v$ on subsets pays the
highest rival bid $p_i$ on each item it wins. Its utility for bundle $S$ is $v(S)$ minus
the sum of those prices. The set valuation need not be additive. A comparison bundle is
priced at the same rival bids, not at the bidder's own submitted prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.9, p. 167, describes separate
second-price auctions for two items. The arbitrary finite bundle utility is used here. -/
def utility {I : Type*} (v : Finset I → ℝ) (p : I → ℝ) (S : Finset I) := v S-∑ i ∈ S, p i

/-- **Worst forgone bundle surplus for a fixed won set.** Submit nonnegative bids $b_i$.
The realized winning set $S$ pays rival prices between zero and bid, with ties won; losing
prices are at least one positive tick $d$ above bid. For an alternative $T$, the greatest
possible utility gain from receiving $T$ instead is its value-minus-bid residual minus that
of $S$, less $d|T\setminus S|$. It is attained by quoting bid on each winning item and bid
plus a tick on each lost item. This single profile attains the bounds for all alternatives.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.9, p. 167, asks about equilibria under
separate second-price payments. The tick-separated worst-price comparison is proved here. -/
theorem pair {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (b : I → ℝ)
    (nn : ∀ i, 0 ≤ b i) (d : ℝ) (hd : 0 < d) (S T : Finset I) :
    let feasible := fun p : I → ℝ => ∀ i, 0 ≤ p i ∧ if i ∈ S then p i ≤ b i else b i + d ≤ p i
    let gain := fun p : I → ℝ => utility v p T - utility v p S
    let bound := utility v b T - utility v b S - d * (T \ S).card
    IsGreatest (gain '' {p | feasible p}) bound := by
  intro feasible gain bound; let high := fun i => if i ∈ S then b i else b i + d
  have legal : feasible high := by
    intro i; by_cases s : i ∈ S <;> simp [high, s, nn, add_nonneg (nn i) hd.le]
  let K := S ∪ T
  have hs : S ⊆ K := subset_union_left
  have ht : T ⊆ K := subset_union_right
  have repr (Q : Finset I) (sub : Q ⊆ K) (p : I → ℝ) :
      (∑ i ∈ Q, p i) = ∑ i ∈ K, if i ∈ Q then p i else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp only [mem_filter]
    exact ⟨fun h => ⟨sub h, h⟩, And.right⟩
  have exact_high : gain high=bound := by
    have sum (Q : Finset I) : (∑ i ∈ Q, high i) = (∑ i ∈ Q, b i) + ((Q \ S).card : ℝ) * d := by
      have term (i : I) : high i = b i + (if i ∉ S then d else 0) := by
        by_cases s : i ∈ S <;> simp [high, s]
      simp_rw [term]; rw [sum_add_distrib,← sum_filter, sum_const, nsmul_eq_mul]
      have eq : Q.filter (fun i => i ∉ S) = Q \ S := by ext; simp
      rw [eq]
    dsimp [gain, bound, utility]; rw [sum T, sum S]; simp; ring
  refine ⟨⟨high, legal, exact_high⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩; rw [← exact_high]
  have t (i : I) : (if i ∈ S then p i else 0) - (if i ∈ T then p i else 0) ≤
      (if i ∈ S then high i else 0) - (if i ∈ T then high i else 0) := by
    have h := (hp i).2
    by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> simp [high, s, t] at * <;> linarith
  have le := sum_le_sum (s := K) (fun i _ => t i); rw [sum_sub_distrib, sum_sub_distrib] at le
  dsimp [gain, utility]; rw [repr T ht p, repr S hs p, repr T ht high, repr S hs high]; linarith

/-- **Uniform regret certificate.** For nonnegative item bids and tick $d>0$, a number $e$
bounds every gain from replacing the won bundle by any other bundle, for every possible
price profile with the specified tick separation, if and only if it passes every ordered
bundle-pair residual comparison. Thus checking the extremal prices of the previous formula
suffices without enumerating price levels. Losing ties are not allowed in this convention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.9, p. 167, specifies itemwise second
prices. The sharp uniform deviation test for fixed bids is derived here. -/
theorem uniform {I : Type*} [DecidableEq I] (v : Finset I → ℝ) (b : I → ℝ)
    (nn : ∀ i, 0 ≤ b i) (d e : ℝ) (hd : 0 < d) :
    (∀ S T p, (∀ i, 0 ≤ p i ∧ if i ∈ S then p i ≤ b i else b i + d ≤ p i) →
      utility v p T - utility v p S ≤ e) ↔
      ∀ S T, utility v b T - utility v b S - d * (T \ S).card ≤ e := by
  constructor
  · intro all S T; obtain ⟨p, hp, eq⟩ := (pair v b nn d hd S T).1
    exact eq ▸ all S T p hp
  · intro cert S T p h; exact ((pair v b nn d hd S T).2 ⟨p, h, rfl⟩).trans (cert S T)

end MathlibExt.GameTheory.TickExposureRegret
