/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Minimum harmful top-promotion campaign in a three-candidate runoff -/

@[expose] public section
namespace MathlibExt.GameTheory.RunoffPromotionBudget

/-- **Loss of the original leader after top promotions.** There are $a$ first-place votes
for A. Among the rest, $b_1,b_2,c_1,c_2$ count respectively BAC, BCA, CAB and CBA, with
each string listing candidates from best to worst. A starts as a first-place leader and
retains its finalist slot on ties. The other slot goes to B on a tie with C. Promoting A
to the top of respectively $x,y,z,w$ ballots of these four types preserves the comparison
between B and C on every ballot. A loses the final only to a strict majority. The split
between ABC and ACB is immaterial to this test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, describes a runoff
between finalists. The harmful top-promotion test is defined here. -/
def Loses (a b₁ b₂ c₁ c₂ x y z w : ℕ) :=
  let N := a + b₁ + b₂ + c₁ + c₂
  x ≤ b₁ ∧ y ≤ b₂ ∧ z ≤ c₁ ∧ w ≤ c₂ ∧
    (if c₁ + c₂ - (z + w) ≤ b₁ + b₂ - (x + y) then 2 * (a + c₁ + x + y + w) < N
      else 2 * (a + b₁ + y + z + w) < N)

/-- **Sharp budget for making the promoted candidate lose.** Suppose A initially leads,
B initially qualifies over C, and A beats or ties B head-to-head. Put $b=b_1+b_2$,
$c=c_1+c_2$, $N=a+b+c$, and $r=b-c+1$. A harmful top-promotion campaign exists within
budget $K$ exactly when $r≤K$, $r≤b$, and
$2[a+b_1+\max(0,r-b_1)]<N$. If feasible its minimum size is $r$. One least campaign
promotes A on $\min(b_1,r)$ BAC ballots and uses BCA ballots for the rest; no C-first ballot
is needed. A first-round absolute majority would also win either head-to-head, so it
cannot produce a spurious harmful campaign in this test.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 13.1.2, p. 217, supplies the runoff
setting. The least promotion count and impossibility certificate are proved here. -/
theorem minimum (a b₁ b₂ c₁ c₂ : ℕ) (lead : max (b₁ + b₂) (c₁ + c₂) ≤ a)
    (qual : c₁ + c₂ ≤ b₁ + b₂) (win : a + b₁ + b₂ + c₁ + c₂ ≤ 2 * (a + c₁)) :
    let b := b₁ + b₂; let c := c₁ + c₂; let N := a + b + c; let r := b - c + 1
    let ok := r ≤ b ∧ 2 * (a + b₁ + (r - b₁)) < N
    let sizes := {k | ∃ x y z w, Loses a b₁ b₂ c₁ c₂ x y z w ∧ x + y + z + w=k}
    (∀ K, (∃ k ∈ sizes, k ≤ K) ↔ r ≤ K ∧ ok) ∧
      (ok → IsLeast sizes r ∧ Loses a b₁ b₂ c₁ c₂ (min b₁ r) (r - b₁) 0 0) ∧
      ∀ x y z w, Loses a b₁ b₂ c₁ c₂ x y z w →
        max (b - (x + y)) (c - (z + w)) ≤ a + x + y + z + w := by
  intro b c N r ok sizes
  have lower x y z w (bad : Loses a b₁ b₂ c₁ c₂ x y z w) : r ≤ x + y + z + w ∧ ok := by
    obtain ⟨hx, hy, hz, hw, h⟩ := bad
    dsimp [ok, N, r, b, c]; split_ifs at h <;> omega
  have witness (h : ok) : Loses a b₁ b₂ c₁ c₂ (min b₁ r) (r - b₁) 0 0 := by
    obtain ⟨rb, less⟩ := h; dsimp [N, r, b, c] at *; dsimp [Loses]; split_ifs <;> omega
  have size : min b₁ r + (r - b₁) + 0 + 0=r := by omega
  have mem (h : ok) : r ∈ sizes := ⟨_, _, 0, 0, witness h, size⟩
  refine ⟨?_, ?_, ?_⟩
  · intro K; constructor
    · rintro ⟨k,⟨x, y, z, w, loss, rfl⟩, le⟩; have h := lower _ _ _ _ loss
      exact ⟨h.1.trans le, h.2⟩
    · rintro ⟨le, h⟩; exact ⟨r, mem h, le⟩
  · intro h; exact ⟨⟨mem h, fun _ ⟨x, y, z, w, loss, e⟩ => e ▸ (lower x y z w loss).1⟩, witness h⟩
  · intro x y z w _; dsimp [b, c]; omega

end MathlibExt.GameTheory.RunoffPromotionBudget
