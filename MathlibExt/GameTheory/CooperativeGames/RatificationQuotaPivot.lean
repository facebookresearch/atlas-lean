/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Pivots under joint signature and delegate requirements -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RatificationQuotaPivot
open Finset

/-- **Ratification after a prefix of an arrival order.** The set $S$ gives all mandatory
signatory positions, numbered from zero. All other positions are ordinary delegates.
After $t$ arrivals the agreement must have every signature and at least $r$ delegates.
The delegate count is the nonnegative difference between prefix length and the number
of signatories already present. With a uniformly random ordering of distinct people,
the set of signature positions is uniform among subsets of the specified size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 12.3.4, p. 208, interprets power as
pivotal arrival probability. The two ratification requirements are defined here. -/
def passed (S : Finset ℕ) (r t : ℕ) := S ⊆ range t ∧ r ≤ t - (S ∩ range t).card

/-- **Two adjacent quotas identify the sizes of both groups.** Suppose there are $k>0$
mandatory signatories and $m$ delegates. At quota $1≤r≤m$, a delegate tips ratification
exactly when all $k$ signature positions are among the first $k+r-1$ arrivals. The total
delegate pivot probability is therefore $\binom{k+r-1}{k}/\binom{k+m}{k}$. Increasing
the quota by one, when feasible, multiplies that probability by $(k+r)/r$. Two adjacent
readings determine $k$ and $m$ uniquely, including the last feasible quota. The result
is about total power for the ordinary delegates, not one delegate's individual share.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 12.3.4, p. 208, concerns a pivotal
member in a random order. The quota formula and adjacent-quota inverse are derived here. -/
theorem quotas (r : ℕ) (positive : 0 < r) :
    let slots := fun k m : ℕ => (range (k + m)).powersetCard k
    let piv := fun (k m r : ℕ) => open scoped Classical in
      (slots k m).filter fun S => ∃ j ∈ range (k + m), j ∉ S ∧ ¬passed S r j ∧ passed S r (j + 1)
    let prob := fun k m r => ((piv k m r).card : ℝ) / (slots k m).card
    (∀ k m : ℕ, r ≤ m → piv k m r=(range (k + r - 1)).powersetCard k ∧
      prob k m r=((k + r - 1).choose k : ℝ) / (k + m).choose k) ∧
      (∀ k m : ℕ, r < m → (r : ℝ) * prob k m (r + 1)=(k + r : ℕ) * prob k m r) ∧
      ∀ k m K M : ℕ, 0 < k → r < m → 0 < K → r < M →
        (prob k m r=prob K M r ∧ prob k m (r + 1)=prob K M (r + 1) ↔ k=K ∧ m=M) := by
  classical
  intro slots piv prob
  have calcP k m t (tp : 0 < t) (tm : t ≤ m) :
      piv k m t=(range (k + t - 1)).powersetCard k := by
    ext S; simp only [piv, slots, mem_filter, mem_powersetCard]; constructor
    · rintro ⟨⟨_, sz⟩, j, _, nj, no, yes⟩
      have sub : S ⊆ range j := by
        intro i hi; have b := mem_range.mp (yes.1 hi); apply mem_range.mpr
        by_contra! e; have id : i=j := by omega
        exact nj (id ▸ hi)
      have old : (S ∩ range j).card=k := by rw [inter_eq_left.mpr sub, sz]
      have new : (S ∩ range (j + 1)).card=k := by rw [inter_eq_left.mpr yes.1, sz]
      have h : ¬t ≤ j - k := fun z => no ⟨sub, old ▸ z⟩
      have a := yes.2; rw [new] at a
      have eq : j=k + t - 1 := by omega
      exact ⟨eq ▸ sub, sz⟩
    · rintro ⟨sub, sz⟩; let j := k + t - 1; have small : j < k + m := by dsimp [j]; omega
      have early : S ⊆ range (j + 1) := sub.trans (range_mono (by omega : j ≤ j + 1))
      have late : j ∉ S := fun h => (Nat.lt_irrefl j) (mem_range.mp (sub h))
      refine ⟨⟨sub.trans (range_mono small.le), sz⟩, j, mem_range.mpr small, late, ?_, ?_⟩
      · rintro ⟨_, d⟩; rw [inter_eq_left.mpr sub, sz] at d; dsimp [j] at d; omega
      · refine ⟨early, ?_⟩; rw [inter_eq_left.mpr early, sz]; dsimp [j]; omega
  have ratio k m t (tp : 0 < t) (tm : t ≤ m) :
      prob k m t=((k + t - 1).choose k : ℝ) / (k + m).choose k := by
    dsimp only [prob]; rw [calcP k m t tp tm]; simp [slots, card_powersetCard]
  have step k m (hm : r < m) : (r : ℝ) * prob k m (r + 1)=(k + r : ℕ) * prob k m r := by
    rw [ratio k m (r + 1) (by omega) (by omega), ratio k m r positive hm.le]
    have e := Nat.choose_mul_succ_eq (k + r - 1) k
    rw [show k + r - 1 + 1=k + r by omega, show k + r - k=r by omega] at e
    rw [show k + (r + 1) - 1=k + r by omega]; push_cast
    have t : ((k + r - 1).choose k : ℝ) * (k + r)=((k + r).choose k : ℝ) * r := by exact_mod_cast e
    linear_combination -t / ((k + m).choose k : ℝ)
  refine ⟨fun k m h => ⟨calcP _ _ _ positive h, ratio _ _ _ positive h⟩, step, ?_⟩
  intro k m K M kp rm KP rM; constructor
  · rintro ⟨x, y⟩
    have num : (0 : ℝ) < (k + r - 1).choose k := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ k + r - 1)
    have denom (a b : ℕ) : (0 : ℝ) < (a + b).choose a := by
      exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b)
    have pos : 0 < prob k m r := by rw [ratio _ _ _ positive rm.le]; exact div_pos num (denom k m)
    have e := step K M rM; rw [← x,← y] at e; have s := step k m rm; push_cast at e s
    have id : k=K := by
      exact_mod_cast (show (k : ℝ)=K by apply mul_right_cancel₀ pos.ne'; linarith only [e, s])
    subst K; rw [ratio _ _ _ positive rm.le, ratio _ _ _ positive rM.le,
      div_eq_div_iff (denom k m).ne' (denom k M).ne'] at x
    have same : (k + m).choose k=(k + M).choose k := by
      exact_mod_cast (mul_left_cancel₀ num.ne' x).symm
    have inc : StrictMono (fun n => (k + n).choose k) := by
      apply strictMono_nat_of_lt_succ; intro n; have up := Nat.choose_succ_left (k + n) k kp
      rw [show k + (n + 1)=k + n + 1 by omega, up]
      have t := Nat.choose_pos (by omega : k - 1 ≤ k + n); omega
    exact ⟨rfl, inc.injective same⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.RatificationQuotaPivot
