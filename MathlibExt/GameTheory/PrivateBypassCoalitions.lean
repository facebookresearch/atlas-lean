/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Blocking coalitions when a common link competes with private routes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PrivateBypassCoalitions

open Finset

/-- **Blocking the all-private profile.** On a finite population numbered $0$ through $n-1$,
player $i$ can pay its private bypass cost $c_i$, or share a link of cost $F$ equally with
all its users. A blocking team is a nonempty subset of players whose members can all lower
their cost strictly by using the common link. Since all players start on private routes,
any strict joint improvement must have exactly this form after dropping nonparticipants.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.2, pp. 156–157: the definition opening the section,
before Remark 8.2.1, gives the equal cost shares. This restricted route model and strict-block
convention are defined here. -/
def Blocks (n : ℕ) (F : ℝ) (c : ℕ → ℝ) (S : Finset ℕ) :=
  S.Nonempty ∧ S ⊆ range n ∧ ∀ i ∈ S, F / (S.card : ℝ) < c i

/-- **A blocking team exists exactly when a prefix can block.** Suppose private costs are
listed in nonincreasing order. For every positive size $k≤n$, the $k$ largest-cost players
can strictly improve together exactly when the last of their costs exceeds $F/k$. The
all-private profile is strongly stable exactly when $c_i≤F/(i+1)$ for each $i<n$. The
strict comparisons for a block matter: a member indifferent to joining does not qualify.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.2, pp. 156–157: the definition opening the section,
before Remark 8.2.1, gives the cost shares. The prefix test for joint deviations from the
private profile is proved here. -/
theorem prefix_test (n : ℕ) (F : ℝ) (c : ℕ → ℝ) (hc : Antitone c) :
    ((∀ S, ¬ Blocks n F c S) ↔ ∀ j < n, c j ≤ F / ((j : ℝ) + 1)) ∧
    ∀ k < n, (∃ S, Blocks n F c S ∧ S.card=k + 1) ↔ Blocks n F c (range (k + 1)) := by
  have test (k : ℕ) (hk : k<n) : Blocks n F c (range (k + 1)) ↔ F / ((k : ℝ) + 1) < c k := by
    constructor
    · intro h; simpa using h.2.2 k (mem_range.mpr (by omega))
    · intro h; refine ⟨⟨0, mem_range.mpr (by omega)⟩, range_mono (by omega), ?_⟩
      intro i hi; rw [card_range, Nat.cast_succ]; exact h.trans_le (hc (by simpa using hi))
  have last {S : Finset ℕ} (k : ℕ) (card : S.card=k + 1) : ∃ j ∈ S, k ≤ j := by
    by_contra! no
    have sub : S ⊆ range k := fun j hj => mem_range.mpr (no j hj)
    have bound := card_le_card sub; rw [card_range, card] at bound; omega
  have lifts {S : Finset ℕ} (h : Blocks n F c S) (k : ℕ) (card : S.card=k + 1) :
      F / ((k : ℝ) + 1) < c k := by
    obtain ⟨j, hj, le⟩ := last k card; have lt := (h.2.2 j hj).trans_le (hc le)
    simpa [card] using lt
  constructor
  · constructor
    · intro stable k hk; exact le_of_not_gt (fun h => stable _ ((test k hk).2 h))
    · intro bound S h; have pos := card_pos.mpr h.1; have cap := card_le_card h.2.1
      rw [card_range] at cap
      let k := S.card - 1; have eq : S.card=k + 1 := by dsimp [k]; omega
      exact (not_lt_of_ge (bound k (by omega))) (lifts h k eq)
  · intro k hk; constructor
    · rintro ⟨S, h, eq⟩; exact (test k hk).2 (lifts h k eq)
    · intro h; exact ⟨_, h, card_range _⟩

/-- **Sharp aggregate cost under strong stability.** For the first $n$ terms of a nonnegative,
nonincreasing private-cost sequence and one nonnegative common cost $F$, the largest possible
total private cost at a strongly stable all-private profile is $F H_n$, where
$H_n=\sum_{i=1}^n1/i$. The schedule $c_i=F/(i+1)$ realizes the bound. For $F>0$ and $n>0$,
opening the common link and having everyone use it costs exactly $F$; thus the harmonic loss
occurs even with one common link. This is a statement about a particular stable profile, not
the best equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 8.2.2, p. 157, gives a harmonic existence
bound for pure Nash equilibria in fair network formation. The all-private strong-equilibrium
optimization and its explicit extremizer are proved here. -/
theorem harmonic (n : ℕ) (F : ℝ) (hF : 0 ≤ F) :
    IsGreatest {v : ℝ | ∃ c : ℕ → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧
      (∀ S, ¬ Blocks n F c S) ∧ v = ∑ i ∈ range n, c i} (F*∑ i ∈ range n, 1 / ((i : ℝ) + 1)) := by
  let c := fun i : ℕ => F / ((i : ℝ) + 1)
  have decreasing : Antitone c := by
    intro i j h
    exact div_le_div_of_nonneg_left hF (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have sum : (∑ i ∈ range n, c i) = F*∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [c]; ring
  constructor
  · exact ⟨c, decreasing, fun _ => div_nonneg hF (by positivity),
      (prefix_test n F c decreasing).1.2 (fun _ _ => le_rfl), sum.symm⟩
  · rintro _ ⟨x, hx, _, stable, rfl⟩; rw [← sum]; apply sum_le_sum; intro i hi
    exact (prefix_test n F x hx).1.1 stable i (mem_range.mp hi)

end MathlibExt.GameTheory.PrivateBypassCoalitions
