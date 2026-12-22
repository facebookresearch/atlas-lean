/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-! # Agreement of pivotal voters across roll-call orders -/

@[expose] public section
namespace MathlibExt.GameTheory.QuotaPivotAgreement

open Finset

/-- **Roll-call layout on the quota axis.** Voter $i$ of positive integer weight $w_i$
starts at the total $s_i$ already accumulated when it arrives. It is pivotal at quotas
$s_i+1$ through $s_i+w_i$ inclusive. Using zero-based quota positions, these are disjoint
half-open integer intervals inside $[0,W)$, where $W$ is total weight. Conversely such
intervals of total length $W$ give a roll-call order by their starts. Zero-weight voters
can be inserted freely and have empty pivotal intervals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3 and Theorem 12.3.5, p. 208, use
weighted votes and arrival orders. The quota-axis layout is defined here. -/
def Layout {I : Type*} (w : I → ℕ) (W : ℕ) (s : I → ℕ) :=
  (∀ i, s i + w i ≤ W) ∧ ∀ i j, i ≠ j → Disjoint (Ico (s i) (s i + w i)) (Ico (s j) (s j + w j))

/-- **Least possible agreement on the pivotal identity.** Use the same voters and integer
weights in two orders and sweep all quotas from one to the total $W$. The other voters
have total weight $L$ and a given layout, and one distinguished voter has maximum weight
$h$. Agreement counts the quota positions at which the same individual is pivotal in both
orders. Its least possible value is $\max(0,h-L)$, equivalently $\max(0,2h-W)$.
It is attained by putting this voter first and then last, keeping all others in the same
relative order. This counts matches of identity, not differences of average voting power.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3 and Theorem 12.3.5, p. 208,
provide the weighted-vote and random-arrival settings. The agreement minimum is proved here. -/
theorem minimum {I : Type*} [Fintype I] (w s : I → ℕ) (h : ℕ) (heavy : ∀ i, w i ≤ h)
    (given : Layout w (∑ i, w i) s) :
    let L := ∑ i, w i; let W := h + L; let v : Option I → ℕ := Option.elim' h w
    let agree := fun (p q : Option I → ℕ) => ∑ i,
      ((Ico (p i) (p i + v i)) ∩ Ico (q i) (q i + v i)).card
    let left : Option I → ℕ := Option.elim' 0 (fun i => h + s i)
    let right : Option I → ℕ := Option.elim' L s
    Layout v W left ∧ Layout v W right ∧ agree left right=h - L ∧
      IsLeast {k : ℕ | ∃ p q, Layout v W p ∧ Layout v W q ∧ agree p q=k} (h - L) := by
  classical
  intro L W v agree left right
  have len i : s i + w i ≤ L := given.1 i
  have sep i j (ne : i ≠ j) (k) (ki : k ∈ Ico (s i) (s i + w i)) (kj : k ∈ Ico (s j) (s j + w j)) :=
    disjoint_left.mp (given.2 i j ne) ki kj
  have ok (a b : ℕ) (ab : a + h ≤ b ∨ b + L ≤ a) (fit : a + h ≤ W) (fit' : b + L ≤ W) :
      Layout v W (Option.elim' a (fun i => b + s i)) := by
    constructor
    · intro i; cases i with
      | none => exact fit
      | some i => change b + s i + w i ≤ W; linarith [len i]
    · intro i j ne; apply disjoint_left.mpr; intro k ki kj
      cases i with
      | none => cases j with
                | none => exact ne rfl
                | some j => change k ∈ Ico a (a + h) at ki
                            change k ∈ Ico (b + s j) (b + s j + w j) at kj
                            simp only [mem_Ico] at ki kj; have z := len j; omega
      | some i => cases j with
                  | none => change k ∈ Ico a (a + h) at kj
                            change k ∈ Ico (b + s i) (b + s i + w i) at ki
                            simp only [mem_Ico] at ki kj; have z := len i; omega
                  | some j => have neq : i ≠ j := fun e => ne (congrArg some e)
                              change k ∈ Ico (b + s i) (b + s i + w i) at ki
                              change k ∈ Ico (b + s j) (b + s j + w j) at kj
                              simp only [mem_Ico] at ki kj
                              exact sep i j neq (k - b) (mem_Ico.mpr (by omega))
                                (mem_Ico.mpr (by omega))
  have lfit : Layout v W left := ok 0 h (Or.inl (by omega)) (by dsimp [W]; omega) le_rfl
  have rfit : Layout v W right := by
    simpa only [Nat.zero_add, right] using
      ok L 0 (Or.inr (by omega)) (by dsimp [W]; omega) (by dsimp [W]; omega)
  have out i : ((Ico (left (some i)) (left (some i) + v (some i))) ∩
      Ico (right (some i)) (right (some i) + v (some i))).card=0 := by
    rw [Ico_inter_Ico, Nat.card_Ico]; change min (h + s i + w i) (s i + w i) - max (h + s i) (s i)=0
    have z := heavy i; omega
  have exactCount : agree left right=h - L := by
    dsimp only [agree]; rw [Fintype.sum_option]; simp_rw [out, sum_const_zero, add_zero]
    rw [Ico_inter_Ico, Nat.card_Ico]; change min (0 + h) (L + h) - max 0 L=h - L; omega
  refine ⟨lfit, rfit, exactCount,⟨⟨left, right, lfit, rfit, exactCount⟩, ?_⟩⟩
  rintro _ ⟨p, q, hp, hq, rfl⟩; dsimp [agree]; rw [Fintype.sum_option]
  have pfit := hp.1 none; have qfit := hq.1 none
  change p none + h ≤ h + L at pfit; change q none + h ≤ h + L at qfit
  rw [Ico_inter_Ico, Nat.card_Ico]
  change h - L ≤ min (p none + h) (q none + h) - max (p none) (q none) + _
  omega

end MathlibExt.GameTheory.QuotaPivotAgreement
